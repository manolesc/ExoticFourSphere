import MonopoleEquations.LinearizationLimits.ChiralAdjointSolutionGaugeInvariance
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SameSpinTransitionNaturality
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem isSolution_of_normSq_eq_zero [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold] [Fact HasAssociatedBundleCocycles] [Fact AtlasPropertiesHold] (hP : P.IsQuaternionicUnitary)
    {B : LiftedPrincipalBundle P 𝒜} {p : ThickeningChoice 𝒜 r s V} (M : ℝ → CompatibleMetric B) (τ : ℝ → GaugeFactor r s → ℝ)
    (η : ℝ → 𝒜.LocalFamily (SelfDualTensor (InfinitesimalGaugeAlgebra r s))) (z : StabilizedConfiguration 𝒜 r s V p.numWords) (hz : z.IsSolution M τ η) (h0 : z.normSq M = 0) :
    p.extension.IsSolution (M z.time) (τ z.time) (η z.time) z.configuration := by
  have MA := (Fact.out (p := HasSmoothOperations)) (M z.time) (fun _ => 0) hP
  have CA := (Fact.out (p := HasSmoothSectionCalculus)) (M z.time).frameGeometry B.negativeActionCocycle B.negativeActionCocycle
  have MeA := (Fact.out (p := IntegralPropertiesHold)) (M z.time).frameGeometry
  have hV : B.negativeActionCocycle.IsOrthogonalCocycle := ((Fact.out (p := HasAssociatedBundleCocycles)) B.negativeActionCocycle hP).negativeActionCocycle_isOrthogonalCocycle
  have hD : B.negativeActionCocycle.IsSmoothSection fun a => P.chiralOperator ((M z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a) := MA.isSmoothSection_chiralOperator hz.isSmoothConfiguration.isConnection hz.isSmoothConfiguration.isSmoothSection
  have hcut := CA.isSmoothSection_indicatorTarget hD
  set u := 𝒜.indicatorTarget fun a => P.chiralOperator ((M z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a) with hu
  have hCF : 𝒜.IsContinuous fun a x => ⟪u a x, u a x⟫ := (CA.isSmooth_inner hV hcut hcut).1
  have h1 : 0 ≤ (M z.time).frameGeometry.integral fun a x => ⟪u a x, u a x⟫ :=
    MeA.integral_nonneg fun a x _ => real_inner_self_nonneg
  have h2 : 0 ≤ ⟪z.spinorParameter, z.spinorParameter⟫ := real_inner_self_nonneg
  have h3 : 0 ≤ ⟪z.curvatureParameter, z.curvatureParameter⟫ := real_inner_self_nonneg
  have hn : ((M z.time).frameGeometry.integral fun a x => ⟪u a x, u a x⟫) + ⟪z.spinorParameter, z.spinorParameter⟫ + ⟪z.curvatureParameter, z.curvatureParameter⟫ = 0 := h0
  have hγF : z.curvatureParameter = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp (by linarith)
  have hint := MeA.eq_zero_of_integral_nonpos hCF (fun a x _ => real_inner_self_nonneg) (by linarith)
  have hDz : ∀ a, ∀ x ∈ 𝒜.chartTarget a, P.chiralOperator ((M z.time).frame a) (z.configuration.potential a) (z.configuration.matterField a) x = 0 := by
    intro a x hx
    have := (inner_self_eq_zero (𝕜 := ℝ)).mp (hint a x hx)
    simpa [hu, FiniteAtlas.indicatorTarget, Set.indicator_of_mem hx] using this
  refine ⟨hz.isSmoothConfiguration, fun a x hx => ?_, hDz, ?_⟩
  · show p.extension.selfDualCurvatureMinusMoment (M z.time) (τ z.time) z.configuration a x = η z.time a x
    rw [hz.curvature_eq a x hx, hγF]
    simp [ThickeningChoice.wordCombination]
  · funext j
    rw [← hz.curvatureParameter_eq_constraint j, hγF]
    rfl

end SameSpinTransitionNaturality
open SameSpinTransitionNaturality

theorem solutionNaturality_of_wordValuesNatural [Fact WordValuesNaturalUnderIsomorphism] [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties] [Fact CurvatureGaugeCovariant] [Fact HasSmoothOperations]
    [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact AtlasPropertiesHold] : ThickeningSpaceGaugeNaturality := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p hp B₁ B₂ z₁ z₂ h hi hcfg hΦ₁ hΦ₂ heq
  have hP : P.IsQuaternionicUnitary := hS.isAdmissible
  have hs : HasSameSpinTransitions B₁.1 B₂.1 := hasSameSpinTransitions_of_common_left B₁.2.1 B₂.2.1
  have hs' : HasSameSpinTransitions B₂.1 B₁.1 := hasSameSpinTransitions_of_common_left B₂.2.1 B₁.2.1
  have hp₁ : p.IsAdmissible B₁.1 := thickening_isAdmissible_of_hasSameSpinTransitions B₁.2.1 hp
  have hp₂ : p.IsAdmissible B₂.1 := thickening_isAdmissible_of_hasSameSpinTransitions B₂.2.1 hp
  obtain ⟨ht, hA, hΦ, -, -⟩ := heq
  have ht' : z₂.time = z₁.time := ht
  have hmet : B₂.metric 𝒟.metric z₂.time = (B₁.metric 𝒟.metric z₁.time).ofSameSpinTransitions hs := by rw [ht']; rfl
  have hA' : 𝒜.EqOnTargets z₂.configuration.potential ((B₁.metric 𝒟.metric z₁.time).applyGauge h z₁.configuration).potential := hA
  have hΦ' : 𝒜.EqOnTargets z₂.configuration.matterField ((B₁.metric 𝒟.metric z₁.time).applyGauge h z₁.configuration).matterField := hΦ
  have part1 := gaugeTransform_mem_chiralAdjointSolutionSet hP hs (B₁.metric 𝒟.metric z₁.time) p hp₁ hi hcfg hΦ₁ hΦ₂ hA' hΦ'
  rw [hmet]
  refine ⟨part1, ?_, ?_⟩
  · intro ξ hξ
    have hi' := isBundleIsomorphism_symm_star hi
    have hc2 : ((B₁.metric 𝒟.metric z₁.time).ofSameSpinTransitions hs).IsSmoothConfiguration z₂.configuration :=
      (isSmoothConfigurationSection_ofSameSpinTransitions hP hs (B₁.metric 𝒟.metric z₁.time) hi hcfg hΦ₂ hA').1
    have hA2 : 𝒜.EqOnTargets z₁.configuration.potential
        (((B₁.metric 𝒟.metric z₁.time).ofSameSpinTransitions hs).applyGauge (fun a x => star (h a x)) z₂.configuration).potential := by
      intro a x hx
      have GC := (Fact.out (p := CurvatureGaugeCovariant)) r s ((B₁.metric 𝒟.metric z₁.time).frame a) (𝒜.chartTarget a) (z₁.configuration.potential a) (h a)
        ((B₁.metric 𝒟.metric z₁.time).frame_isSmoothOn a) (hcfg.isConnection.smooth a) (hi.1 a)
      show z₁.configuration.potential a x = gaugeTransform ((B₁.metric 𝒟.metric z₁.time).frame a) (fun y => star (h a y)) (z₂.configuration.potential a) x
      rw [gaugeTransform_congr_apply _ _ (hA a hx)]
      exact (GC.2.2.2.2.1 hx).symm
    have hΦ2 : 𝒜.EqOnTargets z₁.configuration.matterField
        (((B₁.metric 𝒟.metric z₁.time).ofSameSpinTransitions hs).applyGauge (fun a x => star (h a x)) z₂.configuration).matterField := by
      intro a x hx
      show z₁.configuration.matterField a x = P.groupAction (star (h a x)) (z₂.configuration.matterField a x)
      rw [hΦ a hx]
      show _ = P.groupAction (star (h a x)) (P.groupAction (h a x) (z₁.configuration.matterField a x))
      rw [← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul,
        Unitary.star_mul_self_of_mem ((hi.1 a).mem_unitary x hx), hP.groupAction_one]
      rfl
    have part2 := gaugeTransform_mem_chiralAdjointSolutionSet hP hs' ((B₁.metric 𝒟.metric z₁.time).ofSameSpinTransitions hs) p hp₂ hi' hc2 hΦ₂ hΦ₁ hA2 hΦ2 ξ hξ
    refine ⟨_, part2, Prod.ext ?_ rfl⟩
    funext a x
    by_cases hx : x ∈ 𝒜.chartTarget a
    · simp only [FiniteAtlas.indicatorTarget, ThickenedTargetSpace.gaugeTransform, Set.indicator_of_mem hx]
      rw [← ContinuousLinearMap.mul_apply, ← hP.groupAction_mul,
        Unitary.mul_star_self_of_mem ((hi.1 a).mem_unitary x hx), hP.groupAction_one]
      rfl
    · simp only [FiniteAtlas.indicatorTarget, Set.indicator_of_notMem hx]
      exact hξ.1.2 a x hx
  · intro hsol
    exact ⟨stabilizedSection_mem_chiralAdjointSolutionSet hP (B₁.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation z₁ hsol,
      isSolution_of_normSq_eq_zero hP (B₁.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation z₁ hsol⟩

instance instFactXiNaturality
    [Fact WordValuesNaturalUnderIsomorphism] [Fact DeformationOperatorLocalCalculus] [Fact DeformationOperatorGlobalProperties] [Fact CurvatureGaugeCovariant] [Fact HasSmoothOperations]
    [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] [Fact AtlasPropertiesHold] : Fact ThickeningSpaceGaugeNaturality := ⟨solutionNaturality_of_wordValuesNatural⟩

end MonopoleEquations
