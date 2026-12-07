import MonopoleEquations.SectionSpacesAndFibreAlgebras.ModuliDegreeProperties
import MonopoleEquations.SectionSpacesAndFibreAlgebras.IteratedDerivativeEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations.DegreeHomotopyInvariance
open MonopoleEquations

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
theorem transition_mem_chartTarget {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) : 𝒜.transition a b x ∈ 𝒜.chartTarget b :=
  (𝒜.chart b).map_source hx.2
theorem isOpen_chartTarget (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTarget a) := (𝒜.chart a).open_target
theorem chartTarget_mem_nhds {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : 𝒜.chartTarget a ∈ 𝓝 x := (isOpen_chartTarget a).mem_nhds hx
theorem contDiffOn_section {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} (u : κ.smoothSections)
    (a : Fin 𝒜.numCharts) : ContDiffOn ℝ ∞ (u.1 a) (𝒜.chartTarget a) := u.2.1.1 a
theorem contDiffAt_section_of_mem_chartTarget {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {κ : TransitionCocycle 𝒜 W} (u : κ.smoothSections)
    {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) : ContDiffAt ℝ ∞ (u.1 a) x := (contDiffOn_section u a).contDiffAt (chartTarget_mem_nhds hx)
end

theorem fieldStrength_congr {r s : ℕ} {e : Frame} {A A' : GaugePotential r s} {x : RealFourSpace} (h : A' =ᶠ[𝓝 x] A) :
    fieldStrength e A' x = fieldStrength e A x := by
  have hx : A' x = A x := h.eq_of_nhds
  have hj : ∀ j, (fun y => A' y j) =ᶠ[𝓝 x] fun y => A y j := fun j =>
    h.mono fun y hy => congrArg (fun B : CotangentTensor (InfinitesimalGaugeAlgebra r s) => B j) hy
  simp only [fieldStrength, hx, Frame.directionalDeriv_congr (hj _)]

theorem chiralOperator_congr_of_eventuallyEq {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : QuaternionicRepresentation r s V} {e : Frame} {A A' : GaugePotential r s} {Φ Φ' : RealFourSpace → V} {x : RealFourSpace} (hA : A' x = A x)
    (hΦ : Φ' =ᶠ[𝓝 x] Φ) : P.chiralOperator e A' Φ' x = P.chiralOperator e A Φ x := by
  simp only [QuaternionicRepresentation.chiralOperator, covariantFirstOrderOperator, covariantDerivAlong, QuaternionicRepresentation.positiveSpinorConnection, hA, hΦ.eq_of_nhds, Frame.directionalDeriv_congr hΦ]

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]
  {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜}

def sectionPreimage (𝒟 : DeformationPath B) (O : Set (ℝ × Configuration 𝒜 r s V)) : Set (ℝ × B.configCocycle.smoothSections) :=
  {z | (z.1, 𝒟.configuration z.1 z.2.1) ∈ O}

theorem isSmoothConfiguration_congr [Fact HasSmoothOperations] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {c c' : Configuration 𝒜 r s V} (hc : M.IsSmoothConfiguration c)
    (hA : 𝒜.EqOnTargets c'.potential c.potential) (hΦ : 𝒜.EqOnTargets c'.matterField c.matterField) : M.IsSmoothConfiguration c' where
  isConnection := ((@Fact.out HasSmoothOperations _) M (fun _ => 0) hP).isConnection_congr hc.isConnection hA
  isSmoothSection := ⟨fun a => (hc.isSmoothSection.1 a).congr (fun x hx => hΦ a hx), fun a b x hx => by
    rw [hΦ a hx.1, hΦ b (transition_mem_chartTarget hx)]; exact hc.isSmoothSection.2 a b x hx⟩

theorem isPerturbedSolution_congr [Fact HasSmoothOperations] (hP : P.IsQuaternionicUnitary) (M : CompatibleMetric B) {t : GaugeFactor r s → ℝ}
    {η : 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))} {N : 𝒜.LocalFamily (V → EquationFibre r s V)} {cf cf' : Configuration 𝒜 r s V}
    (h : M.IsPerturbedSolution t η N cf) (hA : 𝒜.EqOnTargets cf'.potential cf.potential) (hΦ : 𝒜.EqOnTargets cf'.matterField cf.matterField) : M.IsPerturbedSolution t η N cf' := by
  refine ⟨isSmoothConfiguration_congr hP M h.1 hA hΦ, fun a x hx => ?_⟩
  have eA : cf'.potential a =ᶠ[𝓝 x] cf.potential a := (hA a).eventuallyEq_of_mem (chartTarget_mem_nhds hx)
  have eΦ : cf'.matterField a =ᶠ[𝓝 x] cf.matterField a := (hΦ a).eventuallyEq_of_mem (chartTarget_mem_nhds hx)
  have hF : P.curvatureResidual t (M.frame a) (cf'.potential a) (cf'.matterField a) x = P.curvatureResidual t (M.frame a) (cf.potential a) (cf.matterField a) x := by
    simp only [QuaternionicRepresentation.curvatureResidual, selfDualFieldStrength, fieldStrength_congr eA, hΦ a hx]
  rw [hF, chiralOperator_congr_of_eventuallyEq (hA a hx) eΦ, hΦ a hx]
  exact h.2 a x hx

theorem mem_congr_of_isGaugeInvariantC1Open [Fact HasSmoothOperations] [Fact HasGaugeActionLaws] (hP : P.IsQuaternionicUnitary) {M : ℝ → CompatibleMetric B}
    {O : Set (ℝ × Configuration 𝒜 r s V)} (hO : IsGaugeInvariantC1Open M O) {t : ℝ} {c c' : Configuration 𝒜 r s V} (h : (t, c) ∈ O)
    (hc' : (M t).IsSmoothConfiguration c') (hA : 𝒜.EqOnTargets c.potential c'.potential) (hΦ : 𝒜.EqOnTargets c.matterField c'.matterField) : (t, c') ∈ O := by
  have hG := (@Fact.out HasGaugeActionLaws _) (M t) (fun _ => 0) hP
  refine hO.mem_of_isGaugeEquivalent t c c' h (isSmoothConfiguration_congr hP (M t) hc' hA hΦ) ⟨fun _ _ => 1, hG.isGaugeTransformation_one, ?_, ?_⟩ <;>
    rw [hG.gaugeTransform_one]
  · exact fun a x hx => (hA a hx).symm
  · exact fun a x hx => (hΦ a hx).symm

variable [MeasurableSpace X] [BorelSpace X]

theorem isSmoothConfiguration_configuration [Fact GeometricSystemCorrespondence] (hP : P.IsQuaternionicUnitary) {𝒟 : DeformationPath B} {J : Set ℝ} (ℛ : OrientedCompletedRealization 𝒟 J) (t : ℝ)
    (u : B.configCocycle.smoothSections) : (𝒟.metric t).IsSmoothConfiguration (𝒟.configuration t u.1) :=
  ((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric t).1 u

theorem exists_section_configuration_eqOnTargets [Fact GeometricSystemCorrespondence] (hP : P.IsQuaternionicUnitary) {𝒟 : DeformationPath B} {J : Set ℝ} (ℛ : OrientedCompletedRealization 𝒟 J) (t : ℝ)
    (c : Configuration 𝒜 r s V) (hc : (𝒟.metric t).IsSmoothConfiguration c) :
    ∃ u : B.configCocycle.smoothSections, 𝒜.EqOnTargets (𝒟.configuration t u.1).potential c.potential ∧ 𝒜.EqOnTargets (𝒟.configuration t u.1).matterField c.matterField :=
  ((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P hP B 𝒟 ℛ.scaledSystem ℛ.isGeometric t).2.1 c hc

theorem isAdmissibleDomain_sectionPreimage (𝒟 : DeformationPath B) {O : Set (ℝ × Configuration 𝒜 r s V)}
    (hcfg : ∀ t (u : B.configCocycle.smoothSections), (𝒟.metric t).IsSmoothConfiguration (𝒟.configuration t u.1)) (hO : IsGaugeInvariantC1Open 𝒟.metric O) :
    𝒟.IsAdmissibleDomain (sectionPreimage 𝒟 O) where
  mem_of_isGaugeEquivalent t u u' hu hg := hO.mem_of_isGaugeEquivalent t _ _ hu (hcfg t u) hg
  exists_jetNormSq_ball_subset := by
    rintro ⟨t, u⟩ hz
    obtain ⟨K, ε, hε, hK⟩ := hO.exists_nhds_subset (t, 𝒟.configuration t u.1) hz (hcfg t u)
    obtain ⟨δ₀, hδ₀, hsm⟩ := exists_pos_succ_mul_sq_lt 1 hε
    have hA : ∀ᶠ t' in 𝓝 t, ∀ a, ∀ y ∈ K.compactPiece a, ∀ j ≤ 1, ‖iteratedFDeriv ℝ j (fun x => 𝒟.referencePotential t' a x) y -
        iteratedFDeriv ℝ j (fun x => 𝒟.referencePotential t a x) y‖ < δ₀ / 2 :=
      Filter.eventually_all.2 fun a => eventually_norm_iteratedFDeriv_snd_sub_lt (isOpen_chartTarget a) (𝒟.contDiffOn_referencePotential a) (K.isCompact a) (K.subset_chartTarget a) 1 t
        (by positivity)
    obtain ⟨δ₁, hδ₁, hA'⟩ := Metric.eventually_nhds_iff.1 hA
    have hCpos : 0 < ‖orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + ‖orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + 1 := by positivity
    have hηpos : 0 < δ₀ / (2 * (‖orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + ‖orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + 1)) := by
      positivity
    have hCη : (‖orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + ‖orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + 1) *
        (δ₀ / (2 * (‖orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + ‖orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + 1))) = δ₀ / 2 := by
      field_simp
    set η := δ₀ / (2 * (‖orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + ‖orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + 1)) with hηdef
    refine ⟨K, min ε (min δ₁ (η ^ 2)), by positivity, ?_⟩
    rintro ⟨t', u'⟩ ht' hj
    have ht1 : |t' - t| < ε := lt_of_lt_of_le ht' (min_le_left _ _)
    have ht2 : dist t' t < δ₁ := by
      rw [Real.dist_eq]; exact lt_of_lt_of_le ht' ((min_le_right _ _).trans (min_le_left _ _))
    have hjet : ∀ a, ∀ x ∈ K.compactPiece a, ∀ j ≤ 1, ‖iteratedFDeriv ℝ j (u'.1 a - u.1 a) x‖ < η := by
      intro a x hx j hj1
      have h3 : ‖iteratedFDeriv ℝ j (u'.1 a - u.1 a) x‖ ^ 2 < η ^ 2 :=
        lt_of_le_of_lt (sq_norm_iteratedFDeriv_le_jetNormSq hj1 (u'.1 a - u.1 a) x)
          (lt_of_lt_of_le (hj a x hx) ((min_le_right _ _).trans (min_le_right _ _)))
      exact lt_of_pow_lt_pow_left₀ 2 hηpos.le h3
    show (t', 𝒟.configuration t' u'.1) ∈ O
    refine hK (t', 𝒟.configuration t' u'.1) (hcfg t' u') ht1 fun a x hx => ?_
    have hxU : x ∈ 𝒜.chartTarget a := K.subset_chartTarget a hx
    have cA : ∀ τ, ContDiffAt ℝ ∞ (fun y => 𝒟.referencePotential τ a y) x := fun τ =>
      (OperatorCoefficientsAlongPath.contDiffOn_slice (𝒟.contDiffOn_referencePotential a) τ).contDiffAt (chartTarget_mem_nhds hxU)
    have cu : ContDiffAt ℝ ∞ (u'.1 a - u.1 a) x := (contDiffAt_section_of_mem_chartTarget u' hxU).sub (contDiffAt_section_of_mem_chartTarget u hxU)
    have eA : (𝒟.configuration t' u'.1).potential a - (𝒟.configuration t u.1).potential a =
        fun y => (𝒟.referencePotential t' a y - 𝒟.referencePotential t a y) + orthogonalSumFst _ _ ((u'.1 a - u.1 a) y) := by
      funext y; simp only [DeformationPath.configuration, Pi.sub_apply, map_sub, orthogonalSumFst_apply]; abel
    have eΦ : (𝒟.configuration t' u'.1).matterField a - (𝒟.configuration t u.1).matterField a =
        fun y => orthogonalSumSnd _ _ ((u'.1 a - u.1 a) y) := by
      funext y; simp only [DeformationPath.configuration, Pi.sub_apply, map_sub, orthogonalSumSnd_apply]
    have hfη : ‖orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ * η ≤ δ₀ / 2 := by
      rw [← hCη]; exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V)])
        hηpos.le
    have hsη : ‖orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ * η ≤ δ₀ / 2 := by
      rw [← hCη]; exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V)])
        hηpos.le
    constructor
    · rw [eA]
      refine lt_of_le_of_lt (jetNormSq_le_of_norm_iteratedFDeriv_le fun j hj1 => ?_) (hsm δ₀ hδ₀.le le_rfl)
      have cf : ContDiffAt ℝ ∞ (fun y => orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V ((u'.1 a - u.1 a) y)) x :=
        (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V).contDiff.contDiffAt.comp x cu
      have cd : ContDiffAt ℝ ∞ (fun y => 𝒟.referencePotential t' a y - 𝒟.referencePotential t a y) x := (cA t').sub (cA t)
      refine (norm_iteratedFDeriv_add_le (f := fun y => 𝒟.referencePotential t' a y - 𝒟.referencePotential t a y)
        (g := fun y => orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V ((u'.1 a - u.1 a) y)) cd cf j).trans ?_
      rw [iteratedFDeriv_sub_apply_of_contDiffAt (cA t') (cA t) j]
      have h1 := hA' ht2 a x hx j hj1
      have h2 := norm_iteratedFDeriv_clm_comp_le (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) cu j
      have h3 := mul_le_mul_of_nonneg_left (hjet a x hx j hj1).le (norm_nonneg (orthogonalSumFst (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V))
      linarith
    · rw [eΦ]
      refine lt_of_le_of_lt (jetNormSq_le_of_norm_iteratedFDeriv_le fun j hj1 => ?_) (hsm δ₀ hδ₀.le le_rfl)
      have h2 := norm_iteratedFDeriv_clm_comp_le (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) cu j
      have h3 := mul_le_mul_of_nonneg_left (hjet a x hx j hj1).le (norm_nonneg (orthogonalSumSnd (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V))
      linarith

theorem tendstoInSmoothTopology_of_tendstoSmoothLocally (𝒟 : DeformationPath B) {t : ℕ → ℝ} {t₀ : ℝ} (ht : Tendsto t atTop (𝓝 t₀))
    {G : ℕ → Configuration 𝒜 r s V} {c₀ : Configuration 𝒜 r s V}
    (hGA : ∀ a, TendstoSmoothLocally atTop (𝒜.chartTarget a) (fun n => (G n).potential a) (c₀.potential a))
    (hGΦ : ∀ a, TendstoSmoothLocally atTop (𝒜.chartTarget a) (fun n => (G n).matterField a) (c₀.matterField a))
    {u : ℕ → B.configCocycle.smoothSections} {u₀ : B.configCocycle.smoothSections}
    (huA : ∀ n, 𝒜.EqOnTargets (𝒟.configuration (t n) (u n).1).potential (G n).potential)
    (huΦ : ∀ n, 𝒜.EqOnTargets (𝒟.configuration (t n) (u n).1).matterField (G n).matterField)
    (hu₀A : 𝒜.EqOnTargets (𝒟.configuration t₀ u₀.1).potential c₀.potential) (hu₀Φ : 𝒜.EqOnTargets (𝒟.configuration t₀ u₀.1).matterField c₀.matterField) :
    𝒜.TendstoInSmoothTopology (fun n => (u n).1) u₀.1 := by
  intro a K k hK hKU ε hε
  obtain ⟨δ₀, hδ₀, hsm⟩ := exists_pos_succ_mul_sq_lt k hε
  have hCpos : 0 < ‖orthogonalSumInl (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + ‖orthogonalSumInr (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + 1 := by positivity
  have hδ : 0 < δ₀ / (2 * (‖orthogonalSumInl (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + ‖orthogonalSumInr (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + 1)) := by positivity
  have hCδ : (‖orthogonalSumInl (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + ‖orthogonalSumInr (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + 1) *
      (δ₀ / (2 * (‖orthogonalSumInl (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + ‖orthogonalSumInr (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + 1))) = δ₀ / 2 := by
    field_simp
  set δ := δ₀ / (2 * (‖orthogonalSumInl (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + ‖orthogonalSumInr (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + 1)) with hδdef
  have h1 := eventually_norm_iteratedFDeriv_sub_le_of_tendstoSmoothLocally (hGA a) hK hKU k hδ
  have h2 := eventually_norm_iteratedFDeriv_sub_le_of_tendstoSmoothLocally (hGΦ a) hK hKU k hδ
  have h3 := ht.eventually (eventually_norm_iteratedFDeriv_snd_sub_lt (isOpen_chartTarget a) (𝒟.contDiffOn_referencePotential a) hK hKU k t₀ hδ)
  filter_upwards [h1, h2, h3] with n e1 e2 e3 x hx
  have hxU : x ∈ 𝒜.chartTarget a := hKU hx
  have cA : ∀ τ, ContDiffAt ℝ ∞ (fun y => 𝒟.referencePotential τ a y) x := fun τ =>
    (OperatorCoefficientsAlongPath.contDiffOn_slice (𝒟.contDiffOn_referencePotential a) τ).contDiffAt (chartTarget_mem_nhds hxU)
  have cGA : ContDiffAt ℝ ∞ ((G n).potential a) x := (e1 x hx).1
  have cGΦ : ContDiffAt ℝ ∞ ((G n).matterField a) x := (e2 x hx).1
  have c0A : ContDiffAt ℝ ∞ (c₀.potential a) x := (hGA a).contDiffOn.contDiffAt (chartTarget_mem_nhds hxU)
  have c0Φ : ContDiffAt ℝ ∞ (c₀.matterField a) x := (hGΦ a).contDiffOn.contDiffAt (chartTarget_mem_nhds hxU)
  have hgerm : (u n).1 a - u₀.1 a =ᶠ[𝓝 x] fun y => orthogonalSumInl (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V
      (((G n).potential a y - c₀.potential a y) - (𝒟.referencePotential (t n) a y - 𝒟.referencePotential t₀ a y)) +
        orthogonalSumInr (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V ((G n).matterField a y - c₀.matterField a y) := by
    filter_upwards [chartTarget_mem_nhds hxU] with y hy
    have ef : ((u n).1 a y - u₀.1 a y).fst =
        ((G n).potential a y - c₀.potential a y) - (𝒟.referencePotential (t n) a y - 𝒟.referencePotential t₀ a y) := by
      rw [← huA n a hy, ← hu₀A a hy]
      simp only [DeformationPath.configuration, ← orthogonalSumFst_apply, map_sub]; abel
    have es : ((u n).1 a y - u₀.1 a y).snd = (G n).matterField a y - c₀.matterField a y := by
      rw [← huΦ n a hy, ← hu₀Φ a hy]
      simp only [DeformationPath.configuration, ← orthogonalSumSnd_apply, map_sub]
    rw [Pi.sub_apply, eq_orthogonalSumInl_add_orthogonalSumInr ((u n).1 a y - u₀.1 a y), ef, es]
  refine lt_of_le_of_lt (jetNormSq_le_of_norm_iteratedFDeriv_le fun j hj => ?_) (hsm δ₀ hδ₀.le le_rfl)
  rw [(hgerm.iteratedFDeriv ℝ j).eq_of_nhds]
  have cp : ContDiffAt ℝ ∞ (fun y => ((G n).potential a y - c₀.potential a y) - (𝒟.referencePotential (t n) a y - 𝒟.referencePotential t₀ a y)) x :=
    (cGA.sub c0A).sub ((cA _).sub (cA _))
  have cq : ContDiffAt ℝ ∞ (fun y => (G n).matterField a y - c₀.matterField a y) x := cGΦ.sub c0Φ
  refine (norm_iteratedFDeriv_clm_comp_add_le (p := fun y => ((G n).potential a y - c₀.potential a y) - (𝒟.referencePotential (t n) a y - 𝒟.referencePotential t₀ a y))
    (q := fun y => (G n).matterField a y - c₀.matterField a y) (orthogonalSumInl (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) (orthogonalSumInr (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V) cp cq j).trans ?_
  have hp := norm_iteratedFDeriv_sub_sub_le (f₃ := fun y => 𝒟.referencePotential (t n) a y) (f₄ := fun y => 𝒟.referencePotential t₀ a y) cGA c0A
    (cA (t n)) (cA t₀) j
  rw [iteratedFDeriv_sub_apply_of_contDiffAt cGΦ c0Φ j]
  have b1 := (e1 x hx).2 j hj
  have b2 := (e2 x hx).2 j hj
  have b3 : ‖iteratedFDeriv ℝ j (fun y => 𝒟.referencePotential (t n) a y) x - iteratedFDeriv ℝ j (fun y => 𝒟.referencePotential t₀ a y) x‖
      < δ := e3 x hx j hj
  have k1 := mul_le_mul_of_nonneg_left (show _ ≤ δ + δ by linarith) (norm_nonneg (orthogonalSumInl (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V))
  have k2 := mul_le_mul_of_nonneg_left b2 (norm_nonneg (orthogonalSumInr (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V))
  have k3 : (‖orthogonalSumInl (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + ‖orthogonalSumInr (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖) * δ ≤
      (‖orthogonalSumInl (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + ‖orthogonalSumInr (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V‖ + 1) * δ :=
    mul_le_mul_of_nonneg_right (by linarith) hδ.le
  have k4 := mul_nonneg (norm_nonneg (orthogonalSumInr (CotangentTensor (InfinitesimalGaugeAlgebra r s)) V)) hδ.le
  nlinarith

theorem isCompactModuloGauge_sectionPreimage [Fact HasSmoothOperations] [Fact HasGaugeActionLaws] (hP : P.IsQuaternionicUnitary) (𝒟 : DeformationPath B) (hη : 𝒟.perturbation = 0)
    {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} {O : Set (ℝ × Configuration 𝒜 r s V)} {S : Set ℝ}
    (hcfg : ∀ t (u : B.configCocycle.smoothSections), (𝒟.metric t).IsSmoothConfiguration (𝒟.configuration t u.1))
    (hsurj : ∀ t (c : Configuration 𝒜 r s V), (𝒟.metric t).IsSmoothConfiguration c →
      ∃ u : B.configCocycle.smoothSections, 𝒜.EqOnTargets (𝒟.configuration t u.1).potential c.potential ∧ 𝒜.EqOnTargets (𝒟.configuration t u.1).matterField c.matterField)
    (hO : IsGaugeInvariantC1Open 𝒟.metric O) (hC : IsCompactModuliFamily 𝒟.metric 𝒟.coupling N O S) : 𝒟.IsCompactModuloGauge N (sectionPreimage 𝒟 O) S := by
  have hη' : ∀ t, 𝒟.perturbation t = 0 := fun t => by rw [hη]; rfl
  have hZ : ∀ z : ℝ × B.configCocycle.smoothSections, 𝒟.IsSolutionInDomain N (sectionPreimage 𝒟 O) z ↔ (z.1, 𝒟.configuration z.1 z.2.1) ∈ O ∧
      (𝒟.metric z.1).IsPerturbedSolution (𝒟.coupling z.1) 0 (N z.1) (𝒟.configuration z.1 z.2.1) := fun z => by
    unfold DeformationPath.IsSolutionInDomain; rw [hη' z.1]; rfl
  refine ⟨fun z hz hS => hC.isIrreducible_of_isPerturbedSolution (z.1, 𝒟.configuration z.1 z.2.1) ((hZ z).1 hz).1 hS ((hZ z).1 hz).2, ?_⟩
  intro z hz
  have hw : ∀ n, ((z n).1, 𝒟.configuration (z n).1 (z n).2.1) ∈ O ∧ (z n).1 ∈ S ∧
      (𝒟.metric (z n).1).IsPerturbedSolution (𝒟.coupling (z n).1) 0 (N (z n).1) (𝒟.configuration (z n).1 (z n).2.1) :=
    fun n => ⟨((hZ _).1 (hz n).1).1, (hz n).2, ((hZ _).1 (hz n).1).2⟩
  obtain ⟨φ, g, z₀, hφ, hg, hz₀O, hz₀S, hz₀sol, htend, hconv⟩ :=
    hC.exists_subseq_gauge_tendsto (fun n => ((z n).1, 𝒟.configuration (z n).1 (z n).2.1)) hw
  obtain ⟨u₀, hu₀A, hu₀Φ⟩ := hsurj z₀.1 z₀.2 hz₀sol.1
  have hgc : ∀ n, (𝒟.metric (z (φ n)).1).IsSmoothConfiguration
      ((𝒟.metric (z (φ n)).1).applyGauge (g n) (𝒟.configuration (z (φ n)).1 (z (φ n)).2.1)) := fun n =>
    ((@Fact.out HasGaugeActionLaws _) (𝒟.metric (z (φ n)).1) (fun _ => 0) hP).isSmoothConfiguration_gaugeTransform (hg n) (hcfg _ _)
  choose u huA huΦ using fun n => hsurj _ _ (hgc n)
  have hGA : ∀ a, TendstoSmoothLocally atTop (𝒜.chartTarget a) (fun n =>
      ((𝒟.metric (z (φ n)).1).applyGauge (g n) (𝒟.configuration (z (φ n)).1 (z (φ n)).2.1)).potential a) (z₀.2.potential a) :=
    fun a => (hconv a).1
  have hGΦ : ∀ a, TendstoSmoothLocally atTop (𝒜.chartTarget a) (fun n =>
      ((𝒟.metric (z (φ n)).1).applyGauge (g n) (𝒟.configuration (z (φ n)).1 (z (φ n)).2.1)).matterField a) (z₀.2.matterField a) :=
    fun a => (hconv a).2
  have htend' : Tendsto (fun n => (z (φ n)).1) atTop (𝓝 z₀.1) := htend
  refine ⟨φ, u, (z₀.1, u₀), hφ, (hZ _).2 ⟨mem_congr_of_isGaugeInvariantC1Open hP hO hz₀O (hcfg _ _)
    (fun a x hx => (hu₀A a hx).symm) (fun a x hx => (hu₀Φ a hx).symm),
    isPerturbedSolution_congr hP _ hz₀sol hu₀A hu₀Φ⟩, hz₀S, htend',
    tendstoInSmoothTopology_of_tendstoSmoothLocally 𝒟 htend' hGA hGΦ huA huΦ hu₀A hu₀Φ, fun n => ⟨g n, hg n, huA n, huΦ n⟩⟩

theorem hasEquationDegree_of_hasPerturbedDegree [Fact HasSmoothOperations] [Fact HasGaugeActionLaws] [Fact GeometricSystemCorrespondence] (hP : P.IsQuaternionicUnitary) {𝒟 : DeformationPath B}
    {J : Set ℝ} (ℛ : OrientedCompletedRealization 𝒟 J) {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)} {O : Set (ℝ × Configuration 𝒜 r s V)} {t : ℝ}
    {n : ℤ} (ht : t ∈ J) (hN : IsEquivariantPointwisePerturbation B N) (hO : IsGaugeInvariantC1Open 𝒟.metric O) (hD : 𝒟.IsAdmissibleDomain (sectionPreimage 𝒟 O))
    (hη : 𝒜.EqOnTargets (𝒟.perturbation t) 0) (h : ℛ.HasPerturbedDegree N (sectionPreimage 𝒟 O) t n) :
    HasEquationDegree (𝒟.metric t) (𝒟.coupling t) (N t) {c | (t, c) ∈ O} n :=
  ⟨𝒟, J, ℛ, N, sectionPreimage 𝒟 O, t, ht, hN, hD, fun _ _ _ => rfl, rfl, hη, fun _ _ _ => rfl, fun u =>
    ⟨fun hu => ⟨_, hu, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
      fun ⟨_, hc', hA, hΦ⟩ => mem_congr_of_isGaugeInvariantC1Open hP hO hc' (isSmoothConfiguration_configuration hP ℛ t u) hA hΦ⟩, h⟩

theorem hasPerturbedDegree_or_neg_of_hasEquationDegree [Fact HasSmoothOperations] [Fact HasGaugeActionLaws] [Fact GeometricSystemCorrespondence] [Fact RealizationDegreeUniqueUpToSign] (hP : P.IsQuaternionicUnitary)
    {𝒟 : DeformationPath B} {J : Set ℝ} (ℛ : OrientedCompletedRealization 𝒟 J) {N : ℝ → 𝒜.LocalFamily (V → EquationFibre r s V)}
    {O : Set (ℝ × Configuration 𝒜 r s V)} {t : ℝ} {n : ℤ} (ht : t ∈ J) (hN : IsEquivariantPointwisePerturbation B N) (hO : IsGaugeInvariantC1Open 𝒟.metric O)
    (hD : 𝒟.IsAdmissibleDomain (sectionPreimage 𝒟 O)) (hη : 𝒜.EqOnTargets (𝒟.perturbation t) 0)
    (h : HasEquationDegree (𝒟.metric t) (𝒟.coupling t) (N t) {c | (t, c) ∈ O} n) :
    ℛ.HasPerturbedDegree N (sectionPreimage 𝒟 O) t n ∨ ℛ.HasPerturbedDegree N (sectionPreimage 𝒟 O) t (-n) := by
  obtain ⟨𝒟₀, J₀, ℛ₀, N₀, O₀, t₀, ht₀, hN₀, hD₀, he, hc, hη₀, hNN, hmem, hdeg⟩ := h
  refine (Fact.out : RealizationDegreeUniqueUpToSign) X 𝒜 r s V P hP B 𝒟₀ 𝒟 J₀ J ℛ₀ ℛ N₀ N O₀ (sectionPreimage 𝒟 O) t₀ t ht₀ ht hN₀ hN
    hD₀ hD he hc ?_ hNN ?_ n hdeg
  · intro a x hx; rw [hη₀ a hx, hη a hx]
  · intro u u' hA hΦ
    rw [hmem u]
    constructor
    · rintro ⟨c', hc', hA', hΦ'⟩
      exact mem_congr_of_isGaugeInvariantC1Open hP hO hc' (isSmoothConfiguration_configuration hP ℛ t u') (fun a x hx => (hA' a hx).trans (hA a hx))
        (fun a x hx => (hΦ' a hx).trans (hΦ a hx))
    · intro hu'
      exact ⟨𝒟.configuration t u'.1, hu', fun a x hx => (hA a hx).symm, fun a x hx => (hΦ a hx).symm⟩

end MonopoleEquations.DegreeHomotopyInvariance
