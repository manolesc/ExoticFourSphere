import MonopoleEquations.BubblingCompactness.GaugeConvergenceStatements
import MonopoleEquations.BubblingCompactness.SmoothLocalConvergenceProperties
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundOperations
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

namespace LocalDataLimit
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}

theorem pow_le_one_add_abs_pow (t : ℝ) {a m : ℕ} (h : a ≤ m) : t ^ a ≤ (1 + |t|) ^ m := by
  have h1 : (1 : ℝ) ≤ 1 + |t| := by linarith [abs_nonneg t]
  calc t ^ a ≤ |t ^ a| := le_abs_self _
    _ = |t| ^ a := abs_pow _ _
    _ ≤ (1 + |t|) ^ a := by
        apply pow_le_pow_left₀ (abs_nonneg t)
        linarith
    _ ≤ (1 + |t|) ^ m := pow_le_pow_right₀ h1 h

def connectionCoefficients (P : QuaternionicRepresentation r s V) : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] (Fin 4 → (V →L[ℝ] V)) :=
  ContinuousLinearMap.pi fun i => P.infinitesimalAction ∘L piLpProj (InfinitesimalGaugeAlgebra r s) i

theorem uniformContDiffBound_gaugeConnection [Fact UniformContDiffBoundClosure] (P : QuaternionicRepresentation r s V) (l : Filter ι) (U : ι → Set RealFourSpace)
    (A : ι → GaugePotential r s) (k : ℕ) (h : UniformContDiffBound l U k A) : UniformContDiffBound l U k fun n => P.gaugeConnection (A n) :=
  ((Fact.out : UniformContDiffBoundClosure) ι RealFourSpace (CotangentTensor (InfinitesimalGaugeAlgebra r s)) (Fin 4 → (V →L[ℝ] V)) ℝ l U).2.2.2.1 k (connectionCoefficients P) A h

def visibleSet (q : RealFourSpace) (O : Set RealFourSpace) : Set RealFourSpace := {y | segment ℝ q y ⊆ O}

theorem visibleSet_subset (q : RealFourSpace) (O : Set RealFourSpace) : visibleSet q O ⊆ O := fun y hy => hy (right_mem_segment ℝ q y)

theorem starConvex_visibleSet (q : RealFourSpace) (O : Set RealFourSpace) : StarConvex ℝ q (visibleSet q O) := by
  rw [starConvex_iff_segment_subset]
  intro y hy z hz
  exact ((convex_segment q y).segment_subset (left_mem_segment ℝ q y) hz).trans hy

theorem isCompact_segment (q y : RealFourSpace) : IsCompact (segment ℝ q y) := by
  rw [segment_eq_image_lineMap]
  exact isCompact_Icc.image AffineMap.lineMap_continuous

theorem isOpen_visibleSet (q : RealFourSpace) {O : Set RealFourSpace} (hO : IsOpen O) : IsOpen (visibleSet q O) := by
  rw [Metric.isOpen_iff]
  intro y hy
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_segment q y).exists_thickening_subset_open hO hy
  refine ⟨δ, hδ, fun y' hy' z hz => hsub ?_⟩
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨θ, hθ, rfl⟩ := hz
  rw [mem_thickening_iff]
  refine ⟨AffineMap.lineMap q y θ, by
    rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ hθ, ?_⟩
  have he : (AffineMap.lineMap q y' θ : RealFourSpace) - AffineMap.lineMap q y θ = θ • (y' - y) := by
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_sub]
    abel
  rw [dist_eq_norm, he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
  have h2 := mem_ball.1 hy'
  rw [dist_eq_norm] at h2
  calc θ * ‖y' - y‖ ≤ 1 * ‖y' - y‖ := mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg _)
    _ < δ := by linarith

def smoothLocus (D : LocalConfiguration r s V) (U : Set RealFourSpace) : Set RealFourSpace :=
  {y | ∃ O, IsOpen O ∧ y ∈ O ∧ O ⊆ U ∧ (D.restrict O).IsSmooth}

theorem isOpen_smoothLocus (D : LocalConfiguration r s V) (U : Set RealFourSpace) : IsOpen (smoothLocus D U) := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨O, hO, hy, hOU, hok⟩
  exact ⟨O, fun z hz => ⟨O, hO, hz, hOU, hok⟩, hO, hy⟩

theorem isSmooth_restrict_of_subset (D : LocalConfiguration r s V) {S S' : Set RealFourSpace} (h : (D.restrict S).IsSmooth) (hS' : IsOpen S')
    (hsub : S' ⊆ S) : (D.restrict S').IsSmooth :=
  ⟨⟨hS', h.frame_isSmoothOn.contDiffOn.mono hsub, fun y hy => h.frame_isSmoothOn.isInvertible y (hsub hy)⟩, h.potential_contDiffOn.mono hsub, h.spinor_contDiffOn.mono hsub⟩

theorem isSmooth_restrict_of_subset_smoothLocus (D : LocalConfiguration r s V) (U S : Set RealFourSpace) (hS : IsOpen S) (hSU : S ⊆ smoothLocus D U) :
    (D.restrict S).IsSmooth := by
  refine ⟨⟨hS, ?_, ?_⟩, ?_, ?_⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro y hy
    obtain ⟨O, hO, hyO, _, hok⟩ := hSU hy
    exact ⟨O, hO, hyO, hok.frame_isSmoothOn.contDiffOn.mono inter_subset_right⟩
  · intro y hy
    obtain ⟨O, hO, hyO, _, hok⟩ := hSU hy
    exact hok.frame_isSmoothOn.isInvertible y hyO
  · apply contDiffOn_of_locally_contDiffOn
    intro y hy
    obtain ⟨O, hO, hyO, _, hok⟩ := hSU hy
    exact ⟨O, hO, hyO, hok.potential_contDiffOn.mono inter_subset_right⟩
  · apply contDiffOn_of_locally_contDiffOn
    intro y hy
    obtain ⟨O, hO, hyO, _, hok⟩ := hSU hy
    exact ⟨O, hO, hyO, hok.spinor_contDiffOn.mono inter_subset_right⟩

theorem eventually_subset_smoothLocus {l : Filter ι} {D : ι → LocalConfiguration r s V} {U : Set RealFourSpace} (hU : IsOpen U)
    (h : EventuallySmoothLocally l D U) {K : Set RealFourSpace} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∀ᶠ n in l, K ⊆ smoothLocus (D n) U := by
  obtain ⟨t, ρ, ht, hKt⟩ := IteratedFDerivLocalBounds.exists_finset_ball_cover_of_isCompact hK
    (fun x ρ => ball x ρ ⊆ U ∧ ∀ᶠ n in l, ((D n).restrict (ball x ρ)).IsSmooth)
    (fun x hx => by
      obtain ⟨ρ, hρ, hev⟩ := h x (hKU hx)
      obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x (hKU hx)
      refine ⟨min ρ ε, lt_min hρ hε, (ball_subset_ball (min_le_right _ _)).trans hεU, ?_⟩
      filter_upwards [hev] with n hn
      exact isSmooth_restrict_of_subset _ hn isOpen_ball (ball_subset_ball (min_le_left _ _)))
  have hall : ∀ᶠ n in l, ∀ x ∈ t, ((D n).restrict (ball x (ρ x))).IsSmooth :=
    (eventually_all_finset t).2 fun x hx => (ht x hx).2.2
  filter_upwards [hall] with n hn y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hKt hy)
  exact ⟨ball x (ρ x), isOpen_ball, hyx, (ht x hx).2.1, hn x hx⟩

theorem fieldJetBound_mono_of_abs_le (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) {d : ℕ} {y : RealFourSpace} {t T : ℝ}
    (h : D.FieldJetBound P d y t) (hT : |t| ≤ T) : D.FieldJetBound P d y T := by
  have pw : ∀ m : ℕ, t ^ m ≤ T ^ m := fun m =>
    (le_abs_self _).trans ((abs_pow t m).le.trans (pow_le_pow_left₀ (abs_nonneg t) hT m))
  exact ⟨fun i j I hI => (h.fieldStrength_jetLe i j I hI).trans (pw _), fun I hI => (h.spinor_jetLe I hI).trans (pw _)⟩

theorem fieldJetBound_restrict_iff (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (S : Set RealFourSpace) {d : ℕ} {y : RealFourSpace} {t : ℝ} :
    (D.restrict S).FieldJetBound P d y t ↔ D.FieldJetBound P d y t :=
  ⟨fun h => ⟨h.fieldStrength_jetLe, h.spinor_jetLe⟩, fun h => ⟨h.fieldStrength_jetLe, h.spinor_jetLe⟩⟩

theorem fieldJetBound_gaugeTransform_of_restrict (P : QuaternionicRepresentation r s V) (D : LocalConfiguration r s V) (S : Set RealFourSpace) (g : RealFourSpace → GaugeAmbientAlgebra r s) {d : ℕ}
    {y : RealFourSpace} {t : ℝ} (h : ((D.restrict S).applyGaugeTransform P g).FieldJetBound P d y t) : (D.applyGaugeTransform P g).FieldJetBound P d y t :=
  ⟨h.fieldStrength_jetLe, h.spinor_jetLe⟩

theorem exists_eventually_fieldJetBound (P : QuaternionicRepresentation r s V) {l : Filter ι} {D : ι → LocalConfiguration r s V} {U : Set RealFourSpace}
    (h : EventuallyJetBoundedLocally P l D U) {K : Set RealFourSpace} (hK : IsCompact K) (hKU : K ⊆ U) (d : ℕ) :
    ∃ t, ∀ᶠ n in l, ∀ y ∈ K, (D n).FieldJetBound P d y t := by
  obtain ⟨s0, ρ, hs, hKs⟩ := IteratedFDerivLocalBounds.exists_finset_ball_cover_of_isCompact hK
    (fun x ρ => ∃ t, ∀ᶠ n in l, ∀ y ∈ ball x ρ, (D n).FieldJetBound P d y t)
    (fun x hx => by obtain ⟨ρ, hρ, ht⟩ := h x (hKU hx); exact ⟨ρ, hρ, ht d⟩)
  have hs' : ∀ x ∈ s0, ∃ t, ∀ᶠ n in l, ∀ y ∈ ball x (ρ x), (D n).FieldJetBound P d y t :=
    fun x hx => (hs x hx).2
  choose! t ht using hs'
  refine ⟨∑ x ∈ s0, |t x|, ?_⟩
  filter_upwards [(eventually_all_finset s0).2 ht] with n hn y hy
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hKs hy)
  exact fieldJetBound_mono_of_abs_le P _ (hn x hx y hyx)
    (Finset.single_le_sum (f := fun x => |t x|) (fun _ _ => abs_nonneg _) hx)

end LocalDataLimit
end MonopoleEquations
