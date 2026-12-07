import MonopoleEquations.RadialAndCylinderGauges.WeightedIntegralFiniteness
import MonopoleEquations.RadialAndCylinderGauges.CylinderCoverGluing
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace DerivativeBoundsAwayFromOrigin

theorem isOpen_puncturedPlane : IsOpen puncturedPlane := isOpen_compl_singleton

theorem continuousOn_iteratedFDeriv_of_contDiffOn {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {f : ℂ → A} (hf : ContDiffOn ℝ ∞ f puncturedPlane)
    (j : ℕ) : ContinuousOn (iteratedFDeriv ℝ j f) puncturedPlane :=
  (hf.continuousOn_iteratedFDerivWithin (mod_cast le_top) isOpen_puncturedPlane.uniqueDiffOn).congr
    fun _ hx => (iteratedFDerivWithin_of_isOpen j isOpen_puncturedPlane hx).symm

theorem isCompact_closedAnnulus (a b : ℝ) : IsCompact {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} :=
  (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    (fun z hz => by simpa using hz.2)

theorem closedAnnulus_subset_puncturedPlane (a b : ℝ) (ha : 0 < a) : {z : ℂ | a ≤ ‖z‖ ∧ ‖z‖ ≤ b} ⊆ puncturedPlane := fun z hz => by
  intro h
  rw [Set.mem_singleton_iff] at h
  rw [Set.mem_setOf_eq, h, norm_zero] at hz; linarith [hz.1]

theorem allDerivsBoundedAwayFromOrigin_of_eq_zero_of_norm_ge {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (hf : ContDiffOn ℝ ∞ f puncturedPlane)
    (R : ℝ) (h0 : ∀ z : ℂ, R ≤ ‖z‖ → f z = 0) : AllDerivsBoundedAwayFromOrigin f := by
  intro j
  obtain ⟨C, hC⟩ := (isCompact_closedAnnulus (1 / 2) (R + 1)).exists_bound_of_continuousOn
    ((continuousOn_iteratedFDeriv_of_contDiffOn hf j).mono (closedAnnulus_subset_puncturedPlane _ _ (by norm_num)))
  refine ⟨max C 0, fun z hz => ?_⟩
  by_cases hR : ‖z‖ ≤ R + 1
  · exact (hC z ⟨hz, hR⟩).trans (le_max_left _ _)
  · have hev : f =ᶠ[𝓝 z] fun _ => 0 := by
      have : {x : ℂ | R < ‖x‖} ∈ 𝓝 z :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds (by simp only [Set.mem_setOf_eq]; linarith)
      filter_upwards [this] with x hx using h0 x (le_of_lt hx)
    have := (hev.iteratedFDeriv ℝ j).eq_of_nhds
    rw [iteratedFDerivNorm, this, iteratedFDeriv_fun_zero]; simp

theorem exists_iteratedFDerivBoundedOn_of_allDerivsBoundedAwayFromOrigin {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (hf : AllDerivsBoundedAwayFromOrigin f) (j : ℕ) :
    ∃ K, ∀ S : Set ℂ, (∀ x ∈ S, 1 / 2 ≤ ‖x‖) → IteratedFDerivBoundedOn j K f S := by
  choose C hC using hf
  refine ⟨∑ i ∈ Finset.range (j + 1), |C i|, fun S hS i hi x hx => ?_⟩
  calc ‖iteratedFDeriv ℝ i f x‖ ≤ C i := hC i x (hS x hx)
    _ ≤ |C i| := le_abs_self _
    _ ≤ _ := Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))

def firstBasisIndex : GaugeAlgebraBasisIndex 2 2 := .inl (0, 0)

def connectionCoord (k : Fin 4) : FieldSpace →L[ℝ] ℝ :=
  (EuclideanSpace.proj firstBasisIndex : GaugeAlgebra →L[ℝ] ℝ) ∘L (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => GaugeAlgebra) k) ∘L orthogonalSumFst (CotangentTensor GaugeAlgebra) MatterSpace

theorem connectionCoord_apply (k : Fin 4) (v : FieldSpace) : connectionCoord k v = v.fst k firstBasisIndex := rfl

def seedTanhCoords : FieldSpace →L[ℝ] ℝ × ℝ := (2 : ℝ) • (connectionCoord 1).prod (connectionCoord 3)

theorem seedTanhCoords_hyperbolicProductSeed (z : ℂ) : seedTanhCoords (hyperbolicProductSeed z) = (Real.tanh z.re, Real.tanh z.im) := by
  have e : seedTanhCoords (hyperbolicProductSeed z) = (2 * connectionCoord 1 (hyperbolicProductSeed z), 2 * connectionCoord 3 (hyperbolicProductSeed z)) := rfl
  rw [e, connectionCoord_apply, connectionCoord_apply]
  simp [hyperbolicProductSeed, diagonalBasisSum, InfinitesimalGaugeAlgebra.basisVector, firstBasisIndex]
  constructor <;> ring

theorem contDiff_eval_uncurry [Fact FrameChangeActionProperties] : ContDiff ℝ ∞ (fun p : BoundedPolynomialMap × MatterSpace => p.1.eval p.2) :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem top_add_one_le_top : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by exact_mod_cast le_top

def perturbationSpinorDeriv (e : ℂ → BoundedPolynomialMap) (c : ℂ → FieldSpace) (z : ℂ) : MatterSpace →L[ℝ] EquationSpace := fderiv ℝ (e z).eval (c z).snd

theorem contDiffOn_snd_comp {c : ℂ → FieldSpace} (hc : ContDiffOn ℝ ∞ c puncturedPlane) : ContDiffOn ℝ ∞ (fun z => (c z).snd) puncturedPlane :=
  (orthogonalSumSnd (CotangentTensor GaugeAlgebra) MatterSpace).contDiff.comp_contDiffOn hc

theorem contDiffOn_perturbationSpinorDeriv [Fact FrameChangeActionProperties] (e : ℂ → BoundedPolynomialMap) (he : ContDiff ℝ ∞ e) (c : ℂ → FieldSpace) (hc : ContDiffOn ℝ ∞ c puncturedPlane) :
    ContDiffOn ℝ ∞ (perturbationSpinorDeriv e c) puncturedPlane := by
  intro z hz
  have h1 : ContDiff ℝ ∞ (Function.uncurry fun (x : ℂ) (w : MatterSpace) => (e x).eval w) :=
    contDiff_eval_uncurry.comp ((he.comp contDiff_fst).prodMk contDiff_snd)
  have h2 : ContDiffAt ℝ ∞ (fun x => (c x).snd) z :=
    (contDiffOn_snd_comp hc).contDiffAt (isOpen_puncturedPlane.mem_nhds hz)
  exact (ContDiffAt.fderiv (f := fun (x : ℂ) (w : MatterSpace) => (e x).eval w) h1.contDiffAt h2 top_add_one_le_top).contDiffWithinAt

theorem zero_eval : (0 : BoundedPolynomialMap).eval = fun _ => 0 := by
  funext w; simp [BoundedPolynomialMap.eval]

theorem perturbationSpinorDeriv_eq_zero_of_norm_ge (e : ℂ → BoundedPolynomialMap) (R : ℝ) (he : ∀ z : ℂ, R ≤ ‖z‖ → e z = 0) (c : ℂ → FieldSpace) (z : ℂ) (hz : R ≤ ‖z‖) :
    perturbationSpinorDeriv e c z = 0 := by
  simp [perturbationSpinorDeriv, he z hz, zero_eval]

def dbarFormCoeff (Z : (ℝ × ℝ) × FieldSpace × (MatterSpace →L[ℝ] EquationSpace) → (FieldSpace →L[ℝ] FieldSpace)) (e : ℂ → BoundedPolynomialMap) (c : ℂ → FieldSpace) (z : ℂ) :
    FieldSpace →L[ℝ] FieldSpace := Z (seedTanhCoords (hyperbolicProductSeed z), c z, perturbationSpinorDeriv e c z)

theorem contDiffOn_dbarFormCoeff [Fact FrameChangeActionProperties] [Fact SeedReferenceProperties] (Z : (ℝ × ℝ) × FieldSpace × (MatterSpace →L[ℝ] EquationSpace) → (FieldSpace →L[ℝ] FieldSpace))
    (hZ : ContDiff ℝ ∞ Z) (e : ℂ → BoundedPolynomialMap) (he : ContDiff ℝ ∞ e) (c : ℂ → FieldSpace) (hc : ContDiffOn ℝ ∞ c puncturedPlane) :
    ContDiffOn ℝ ∞ (dbarFormCoeff Z e c) puncturedPlane :=
  hZ.comp_contDiffOn (((seedTanhCoords.contDiff.comp (Fact.out : SeedReferenceProperties).1).contDiffOn).prodMk
    (hc.prodMk (contDiffOn_perturbationSpinorDeriv e he c hc)))

set_option synthInstance.maxHeartbeats 400000 in
theorem allDerivsBoundedAwayFromOrigin_dbarFormCoeff [Fact FrameChangeActionProperties] [Fact SeedReferenceProperties] [Fact AwayFromOriginCalculus] (Z : (ℝ × ℝ) × FieldSpace × (MatterSpace →L[ℝ] EquationSpace) → (FieldSpace →L[ℝ] FieldSpace))
    (hZ : ContDiff ℝ ∞ Z) (e : ℂ → BoundedPolynomialMap) (he : ContDiff ℝ ∞ e) (R : ℝ) (he0 : ∀ z : ℂ, R ≤ ‖z‖ → e z = 0)
    (c : ℂ → FieldSpace) (hc : ContDiffOn ℝ ∞ c puncturedPlane) (bc : AllDerivsBoundedAwayFromOrigin c) : AllDerivsBoundedAwayFromOrigin (dbarFormCoeff Z e c) := by
  have sseed : ContDiff ℝ ∞ hyperbolicProductSeed := (Fact.out : SeedReferenceProperties).1
  have bseed : AllDerivsBoundedAwayFromOrigin hyperbolicProductSeed := fun j => by
    obtain ⟨C, hC⟩ := (Fact.out : SeedReferenceProperties).2.1 j
    exact ⟨C, fun z _ => hC z⟩
  have hq := contDiffOn_perturbationSpinorDeriv e he c hc
  have bq : AllDerivsBoundedAwayFromOrigin (perturbationSpinorDeriv e c) := allDerivsBoundedAwayFromOrigin_of_eq_zero_of_norm_ge _ hq R fun z hz => perturbationSpinorDeriv_eq_zero_of_norm_ge e R he0 c z hz
  have hFC := (Fact.out : AwayFromOriginCalculus)
  have i1 : FiniteDimensional ℝ (MatterSpace →L[ℝ] EquationSpace) := inferInstance
  have i2 : FiniteDimensional ℝ (FieldSpace × (MatterSpace →L[ℝ] EquationSpace)) := inferInstance
  have i3 : FiniteDimensional ℝ (FieldSpace × (FieldSpace × (MatterSpace →L[ℝ] EquationSpace))) := inferInstance
  have i4 : FiniteDimensional ℝ (FieldSpace →L[ℝ] FieldSpace) := inferInstance
  have b1 : AllDerivsBoundedAwayFromOrigin fun z => (c z, perturbationSpinorDeriv e c z) :=
    ((hFC FieldSpace (MatterSpace →L[ℝ] EquationSpace) FieldSpace).2.2.2.1 c (perturbationSpinorDeriv e c) hc hq bc bq).1
  have b2 : AllDerivsBoundedAwayFromOrigin fun z => (hyperbolicProductSeed z, (c z, perturbationSpinorDeriv e c z)) :=
    ((hFC FieldSpace (FieldSpace × (MatterSpace →L[ℝ] EquationSpace)) FieldSpace).2.2.2.1 hyperbolicProductSeed (fun z => (c z, perturbationSpinorDeriv e c z)) sseed.contDiffOn (hc.prodMk hq) bseed b1).1
  have hP : ContDiffOn ℝ ∞ (fun z => (hyperbolicProductSeed z, (c z, perturbationSpinorDeriv e c z))) puncturedPlane := sseed.contDiffOn.prodMk (hc.prodMk hq)
  have hG : ContDiff ℝ ∞ fun p : FieldSpace × (FieldSpace × (MatterSpace →L[ℝ] EquationSpace)) => Z (seedTanhCoords p.1, p.2) :=
    hZ.comp ((seedTanhCoords.contDiff.comp contDiff_fst).prodMk contDiff_snd)
  have b3 := ((hFC (FieldSpace × (FieldSpace × (MatterSpace →L[ℝ] EquationSpace))) (FieldSpace × (FieldSpace × (MatterSpace →L[ℝ] EquationSpace))) (FieldSpace →L[ℝ] FieldSpace)).2.2.2.1
    (fun z => (hyperbolicProductSeed z, (c z, perturbationSpinorDeriv e c z))) (fun z => (hyperbolicProductSeed z, (c z, perturbationSpinorDeriv e c z))) hP hP b2 b2).2.2
    (fun p : FieldSpace × (FieldSpace × (MatterSpace →L[ℝ] EquationSpace)) => Z (seedTanhCoords p.1, p.2)) hG
  exact b3

theorem warpedMetric_fields_eq_of_one_le_norm [Fact InterpolatedMetricFamilyProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    (warpedMetric τ).logConformalFactor z = hyperbolicPlaneProductMetric.logConformalFactor z ∧ (warpedMetric τ).firstFiberWarp z = hyperbolicPlaneProductMetric.firstFiberWarp z ∧ (warpedMetric τ).secondFiberWarp z = hyperbolicPlaneProductMetric.secondFiberWarp z := by
  obtain ⟨h1, h2, h3⟩ := ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 τ hτ).2.2.2.2 z |>.1 hz
  exact ⟨h1, h2, h3⟩

theorem warpedMetric_volumeDensity_eq_coshWeight [Fact InterpolatedMetricFamilyProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    (warpedMetric τ).volumeDensity z = coshWeight z := by
  obtain ⟨h1, h2, h3⟩ := ((Fact.out : InterpolatedMetricFamilyProperties).2.2.2.2.2.1 τ hτ).2.2.2.2 z |>.1 hz
  simp [WarpedMetric.volumeDensity, WarpedMetric.fiberWarpProduct, h1, h2, h3, coshWeight]

theorem perturbedLinearization_gaugeFixing_eq_of_one_lt_norm [Fact InterpolatedMetricFamilyProperties] [Fact SeedReferenceProperties] {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (t : GaugeFactor 2 2 → ℝ) (e : ℂ → BoundedPolynomialMap)
    (c v : ℂ → FieldSpace) (z : ℂ) (hz : 1 < ‖z‖) :
    perturbedLinearization t (warpedMetric τ) e c v z = perturbedLinearization t hyperbolicPlaneProductMetric e c v z ∧ gaugeFixingCondition t (warpedMetric τ) c v z = gaugeFixingCondition t hyperbolicPlaneProductMetric c v z := by
  have hev : ∀ᶠ x in 𝓝 z, (warpedMetric τ).logConformalFactor x = hyperbolicPlaneProductMetric.logConformalFactor x ∧ (warpedMetric τ).firstFiberWarp x = hyperbolicPlaneProductMetric.firstFiberWarp x ∧ (warpedMetric τ).secondFiberWarp x = hyperbolicPlaneProductMetric.secondFiberWarp x ∧ c x = c x := by
    have : {x : ℂ | 1 < ‖x‖} ∈ 𝓝 z := (isOpen_lt continuous_const continuous_norm).mem_nhds hz
    filter_upwards [this] with x hx
    exact ⟨(warpedMetric_fields_eq_of_one_le_norm hτ x hx.le).1, (warpedMetric_fields_eq_of_one_le_norm hτ x hx.le).2.1, (warpedMetric_fields_eq_of_one_le_norm hτ x hx.le).2.2, rfl⟩
  have h := ((Fact.out : SeedReferenceProperties).2.2.2.2.2.2 (warpedMetric τ) hyperbolicPlaneProductMetric c c z hev).2.2.2 t v v (Eventually.of_forall fun _ => rfl)
  refine ⟨?_, h.2⟩
  simp only [perturbedLinearization, h.1]

end DerivativeBoundsAwayFromOrigin
end MonopoleEquations
