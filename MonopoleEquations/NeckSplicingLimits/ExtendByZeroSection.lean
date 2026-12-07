import MonopoleEquations.NeckSplicingLimits.BubbleRescalingNaturality
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleRescaling

theorem det_ne_zero_of_isInvertible {L : RealFourSpace →L[ℝ] RealFourSpace} (hL : L.IsInvertible) : L.det ≠ 0 := by
  obtain ⟨Le, rfl⟩ := hL
  exact Le.toLinearEquiv.isUnit_det'.ne_zero

theorem continuousOn_volumeDensity {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) : ContinuousOn e.volumeDensity U := by
  have h1 : ContinuousOn (fun x => (e x).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn he.contDiffOn.continuousOn
  have h2 : ContinuousOn (fun x => |(e x).det|) U := h1.abs
  exact h2.inv₀ fun x hx => by simpa using det_ne_zero_of_isInvertible (he.isInvertible x hx)

theorem volumeDensity_nonneg (e : Frame) (x : RealFourSpace) : 0 ≤ e.volumeDensity x := inv_nonneg.2 (abs_nonneg _)

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

omit [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] in
theorem _root_.MonopoleEquations.CompatibleMetric.frameGeometry_frame (M : CompatibleMetric B) : M.frameGeometry.frame = M.frame := rfl

theorem vanishesOn_compl_extendByZero {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (κ : TransitionCocycle 𝒜 W)
    (a : Fin 𝒜.numCharts) {f : RealFourSpace → W} {L : Set RealFourSpace} (hf : ∀ x, x ∉ L → f x = 0) :
    𝒜.VanishesOn ((𝒜.chart a).symm '' L)ᶜ (κ.extendByZero a f) := by
  intro b x hx
  unfold TransitionCocycle.extendByZero
  split_ifs with h
  · have hs : (𝒜.chart b).symm x ∈ (𝒜.chart a).source := h.2
    have : f (𝒜.transition b a x) = 0 := hf _ fun hm => hx.2 ⟨_, hm, by
      simp only [FiniteAtlas.transition, Function.comp]; exact (𝒜.chart a).left_inv hs⟩
    simp [this]
  · rfl

theorem isCompact_chart_symm_image (a : Fin 𝒜.numCharts) {L : Set RealFourSpace} (hL : IsCompact L) (hLU : L ⊆ 𝒜.chartTarget a) :
    IsCompact ((𝒜.chart a).symm '' L) :=
  hL.image_of_continuousOn ((𝒜.chart a).continuousOn_symm.mono hLU)

theorem extendByZero_mem_smoothSections_and_eq [h1 : Fact ExtensionByZeroProperties] [h2 : Fact DeformationOperatorGlobalProperties] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) (a : Fin 𝒜.numCharts)
    {L : Set RealFourSpace} (hL : IsCompact L) (hLU : L ⊆ 𝒜.chartTarget a) {f : RealFourSpace → DeformationTargetFiber r s V} (hf : ContDiff ℝ ∞ f)
    (hfL : tsupport f ⊆ L) :
    B.negativeFieldCocycle.extendByZero a f ∈ B.negativeFieldCocycle.smoothSections ∧ ∀ x ∈ 𝒜.chartTarget a, B.negativeFieldCocycle.extendByZero a f a x = f x := by
  have hv : B.negativeFieldCocycle.IsOrthogonalCocycle := ((h2.out r s V X P 𝒜 B M hP)).2.1
  exact (h1.out X 𝒜 (DeformationTargetFiber r s V) B.negativeFieldCocycle hv a L hL hLU).1 f hf hfL

theorem l2Inner_adjointChiralCodiffOperator_extendByZero [Fact ExtensionByZeroProperties] [h2 : Fact DeformationOperatorGlobalProperties] [hM : Fact IntegralPropertiesHold] [hA : Fact AtlasPropertiesHold]
    [hC : Fact HasSmoothSectionCalculus] [Fact DeformationOperatorIsCovariantFirstOrder] (M : CompatibleMetric B) (hP : P.IsQuaternionicUnitary) (Ap : Fin 𝒜.numCharts → GaugePotential r s)
    (hAp : M.IsConnection Ap) (a : Fin 𝒜.numCharts) {L : Set RealFourSpace} (hL : IsCompact L) (hLU : L ⊆ 𝒜.chartTarget a)
    {f : RealFourSpace → DeformationTargetFiber r s V} (hf : ContDiff ℝ ∞ f) (hfL : tsupport f ⊆ L) (hf0 : ∀ x, x ∉ L → f x = 0)
    (u : 𝒜.LocalFamily (DeformationDomainFiber r s V)) (hu : u ∈ B.positiveFieldCocycle.smoothSections) :
    M.l2Inner (fun b x => P.adjointChiralCodiffOperator (M.frame b) (Ap b) (B.negativeFieldCocycle.extendByZero a f b) x) u =
      ∫ x, ⟪P.adjointChiralCodiffOperator (M.frame a) (Ap a) f x, u a x⟫ * (M.frame a).volumeDensity x := by
  have D := h2.out r s V X P 𝒜 B M hP
  obtain ⟨hσ, hσa⟩ := extendByZero_mem_smoothSections_and_eq M hP a hL hLU hf hfL
  have hDm : B.positiveFieldCocycle.IsSmoothSection (M.localDeformationAdjoint Ap (B.negativeFieldCocycle.extendByZero a f)) :=
    (D.2.2.2.2.2.2.2.2 Ap hAp).2.2.2.1 _ hσ.1
  have hcf := ((hC.out M.frameGeometry B.positiveFieldCocycle B.positiveFieldCocycle).isSmooth_inner D.1 hDm hu.1).1
  have AA := hA.out 𝒜
  have MA := hM.out M.frameGeometry
  change M.frameGeometry.integral (fun b x => ⟪M.localDeformationAdjoint Ap (B.negativeFieldCocycle.extendByZero a f) b x, u b x⟫) = _
  rw [MA.int_eq_setIntegral_chart_of_isCompact a hcf hL hLU]
  · have hU : IsOpen (𝒜.chartTarget a) := AA.isOpen_chartTarget a
    have h0 : ∀ x, x ∉ 𝒜.chartTarget a → ⟪P.adjointChiralCodiffOperator (M.frame a) (Ap a) f x, u a x⟫ * (M.frame a).volumeDensity x = 0 := by
      intro x hx
      rw [hu.2 a x hx, inner_zero_right, zero_mul]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
    refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
    have hev : f =ᶠ[𝓝 x] B.negativeFieldCocycle.extendByZero a f a := by
      filter_upwards [hU.mem_nhds hx] with y hy using (hσa y hy).symm
    have := adjointChiralCodiffOperator_congr P hP (M.frame a) (Ap a) (hf.differentiable (by simp) x) hev
    simp only [CompatibleMetric.localDeformationAdjoint, M.frameGeometry_frame]
    rw [this]
  · intro p hp
    have hsrc := AA.mem_chart_chartIndex_source p
    set b := 𝒜.chartIndex p
    have hx : 𝒜.chart b p ∈ 𝒜.chartTarget b := (𝒜.chart b).map_source hsrc
    have hcl : IsClosed ((𝒜.chart a).symm '' L) := (isCompact_chart_symm_image a hL hLU).isClosed
    have hO : IsOpen (𝒜.chartTargetOver ((𝒜.chart a).symm '' L)ᶜ b) := AA.isOpen_chartImage _ hcl.isOpen_compl b
    have hxO : 𝒜.chart b p ∈ 𝒜.chartTargetOver ((𝒜.chart a).symm '' L)ᶜ b :=
      ⟨hx, by simp only [mem_preimage, (𝒜.chart b).left_inv hsrc]; exact hp⟩
    have hvan := vanishesOn_compl_extendByZero B.negativeFieldCocycle a hf0
    have hev : (fun _ => (0 : DeformationTargetFiber r s V)) =ᶠ[𝓝 (𝒜.chart b p)] B.negativeFieldCocycle.extendByZero a f b := by
      filter_upwards [hO.mem_nhds hxO] with y hy using (hvan b y hy).symm
    show ⟪P.adjointChiralCodiffOperator (M.frame b) (Ap b) (B.negativeFieldCocycle.extendByZero a f b) (𝒜.chart b p), u b (𝒜.chart b p)⟫ = 0
    rw [← adjointChiralCodiffOperator_congr P hP _ _ (differentiableAt_const _) hev, adjointChiralCodiffOperator_zero P hP, inner_zero_left]

end BubbleRescaling
end MonopoleEquations
