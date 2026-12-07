import MonopoleEquations.ProductDecompositionDegree.ConfigurationActionMiddleComponent
import MonopoleEquations.ProductDecompositionDegree.ConfigurationActionLastComponent
import MonopoleEquations.ProductDecompositionDegree.EquationActionComponents
import MonopoleEquations.ProductDecompositionDegree.SmoothGaugeRestrictionExistence
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace GaugeActionRestriction

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {S : CoupledTheoryData r s s₁ V V₁ W 𝒜}

set_option maxHeartbeats 1600000 in
theorem configEquiv_fst_action [Fact ContinuousExtensionProperties] [Fact ScaledSystemValid] [Fact FibreAlgebraOperationsContinuousLinear] [Fact PassiveBlockFibreAlgebra] [Fact GaugeGroupSurjective] [ConnectedSpace X]
    (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting} (hY : Y.IsCompatible) (γ : S.realization.gaugeGroup) {γ₁ : S.reducedRealization.gaugeGroup}
    (hγ₁ : S.reducedRealization.gaugeGroupValue γ₁ = Y.algebraRestriction (S.realization.groupToAlgebra γ)) (x : S.configScale.CompletedLevel (7 + 1)) :
    (Y.configEquiv (S.realization.gaugeSystem.configurationAction γ x)).1 = S.reducedRealization.gaugeSystem.configurationAction γ₁ (Y.configEquiv x).1 := by
  have hGr : GaugeGroupSurjective := @Fact.out GaugeGroupSurjective _
  obtain ⟨hg1, -, hg3⟩ := hGr X 𝒜 ‹_› r s s₁ V V₁ W S hS Y hY
  let K : S.configScale.CompletedLevel (7 + 1) →L[ℝ] S.subConfigScale.CompletedLevel (7 + 1) :=
    ContinuousLinearMap.fst ℝ _ _ ∘L Y.configEquiv.toContinuousLinearMap
  have key := hg3 (S.configScale.CompletedLevel (7 + 1) →L[ℝ] S.subConfigScale.CompletedLevel (7 + 1))
    (fun v => K ∘L S.algebraScale.bilinearExtension S.configScale S.configScale (7 + 2) (7 + 1) (7 + 1) S.realization.scaledSystem.configRep v)
    (fun v => S.subAlgebraScale.bilinearExtension S.subConfigScale S.subConfigScale (7 + 2) (7 + 1) (7 + 1) S.reducedRealization.scaledSystem.configRep (Y.algebraRestriction v) ∘L K)
    (continuous_const.clm_comp (S.algebraScale.bilinearExtension S.configScale S.configScale (7 + 2) (7 + 1) (7 + 1) S.realization.scaledSystem.configRep).continuous)
    (((S.subAlgebraScale.bilinearExtension S.subConfigScale S.subConfigScale (7 + 2) (7 + 1) (7 + 1) S.reducedRealization.scaledSystem.configRep).continuous.comp
      Y.algebraRestriction.continuous).clm_comp continuous_const) (fun g w γ' hg hw hγ' => ?_) γ
  · calc (Y.configEquiv (S.realization.gaugeSystem.configurationAction γ x)).1 = K (S.algebraScale.bilinearExtension S.configScale S.configScale (7 + 2) (7 + 1) (7 + 1) S.realization.scaledSystem.configRep
          (S.realization.groupToAlgebra γ) x) := by rw [S.realization.isLevelCompletion.configurationAction_eq]; rfl
      _ = S.subAlgebraScale.bilinearExtension S.subConfigScale S.subConfigScale (7 + 2) (7 + 1) (7 + 1) S.reducedRealization.scaledSystem.configRep (Y.algebraRestriction (S.realization.groupToAlgebra γ)) (K x) :=
          congrArg (fun L : S.configScale.CompletedLevel (7 + 1) →L[ℝ] S.subConfigScale.CompletedLevel (7 + 1) => L x) key
      _ = S.reducedRealization.gaugeSystem.configurationAction γ₁ (Y.configEquiv x).1 := by rw [S.reducedRealization.isLevelCompletion.configurationAction_eq, hγ₁]; rfl
  · obtain ⟨γ₁', hγ₁'⟩ := hg1 γ'
    obtain ⟨w₁, hsm⟩ := exists_smoothGaugeWithRestriction hS hY hg hw hγ' hγ₁'
    refine ContinuousLinearMap.ext fun x => ?_
    show K (S.algebraScale.bilinearExtension S.configScale S.configScale (7 + 2) (7 + 1) (7 + 1) S.realization.scaledSystem.configRep (S.realization.groupToAlgebra γ') x) =
      S.subAlgebraScale.bilinearExtension S.subConfigScale S.subConfigScale (7 + 2) (7 + 1) (7 + 1) S.reducedRealization.scaledSystem.configRep (Y.algebraRestriction (S.realization.groupToAlgebra γ')) (K x)
    have e1 : S.algebraScale.bilinearExtension S.configScale S.configScale (7 + 2) (7 + 1) (7 + 1) S.realization.scaledSystem.configRep (S.realization.groupToAlgebra γ') x = S.realization.gaugeSystem.configurationAction γ' x :=
      (S.realization.isLevelCompletion.configurationAction_eq γ' x).symm
    have e2 : S.subAlgebraScale.bilinearExtension S.subConfigScale S.subConfigScale (7 + 2) (7 + 1) (7 + 1) S.reducedRealization.scaledSystem.configRep (Y.algebraRestriction (S.realization.groupToAlgebra γ')) (K x) =
        S.reducedRealization.gaugeSystem.configurationAction γ₁' (K x) :=
      (congrArg (fun v => S.subAlgebraScale.bilinearExtension S.subConfigScale S.subConfigScale (7 + 2) (7 + 1) (7 + 1) S.reducedRealization.scaledSystem.configRep v (K x)) hγ₁').symm.trans
        (S.reducedRealization.isLevelCompletion.configurationAction_eq γ₁' (K x)).symm
    exact (congrArg K e1).trans ((configEquiv_fst_action_of_smoothGauge hS hY hsm x).trans e2.symm)

end GaugeActionRestriction
end MonopoleEquations
