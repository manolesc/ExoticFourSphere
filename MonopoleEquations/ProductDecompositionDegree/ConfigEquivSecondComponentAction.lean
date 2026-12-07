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
theorem configEquiv_snd_fst_action [Fact ContinuousExtensionProperties] [Fact ScaledSystemValid] [Fact FibreAlgebraOperationsContinuousLinear] [Fact PassiveBlockFibreAlgebra] [Fact GaugeGroupSurjective] [ConnectedSpace X]
    (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting} (hY : Y.IsCompatible) (γ : S.realization.gaugeGroup) (x : S.configScale.CompletedLevel (7 + 1)) :
    (Y.configEquiv (S.realization.gaugeSystem.configurationAction γ x)).2.1 = (Y.configEquiv x).2.1 := by
  have hGr : GaugeGroupSurjective := @Fact.out GaugeGroupSurjective _
  obtain ⟨hg1, -, hg3⟩ := hGr X 𝒜 ‹_› r s s₁ V V₁ W S hS Y hY
  let K : S.configScale.CompletedLevel (7 + 1) →L[ℝ] Y.oneFormScale.CompletedLevel (7 + 1) :=
    ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L Y.configEquiv.toContinuousLinearMap
  have key := hg3 (S.configScale.CompletedLevel (7 + 1) →L[ℝ] Y.oneFormScale.CompletedLevel (7 + 1))
    (fun v => K ∘L S.algebraScale.bilinearExtension S.configScale S.configScale (7 + 2) (7 + 1) (7 + 1) S.realization.scaledSystem.configRep v) (fun _ => K)
    (continuous_const.clm_comp (S.algebraScale.bilinearExtension S.configScale S.configScale (7 + 2) (7 + 1) (7 + 1) S.realization.scaledSystem.configRep).continuous) continuous_const (fun g w γ' hg hw hγ' => ?_) γ
  · calc (Y.configEquiv (S.realization.gaugeSystem.configurationAction γ x)).2.1 = K (S.algebraScale.bilinearExtension S.configScale S.configScale (7 + 2) (7 + 1) (7 + 1) S.realization.scaledSystem.configRep (S.realization.groupToAlgebra γ) x) := by rw [S.realization.isLevelCompletion.configurationAction_eq]; rfl
      _ = K x := congrArg (fun L : S.configScale.CompletedLevel (7 + 1) →L[ℝ] Y.oneFormScale.CompletedLevel (7 + 1) => L x) key
  · obtain ⟨γ₁', hγ₁'⟩ := hg1 γ'
    obtain ⟨w₁, hsm⟩ := exists_smoothGaugeWithRestriction hS hY hg hw hγ' hγ₁'
    refine ContinuousLinearMap.ext fun x => ?_
    show K (S.algebraScale.bilinearExtension S.configScale S.configScale (7 + 2) (7 + 1) (7 + 1) S.realization.scaledSystem.configRep (S.realization.groupToAlgebra γ') x) = K x
    have e1 : S.algebraScale.bilinearExtension S.configScale S.configScale (7 + 2) (7 + 1) (7 + 1) S.realization.scaledSystem.configRep (S.realization.groupToAlgebra γ') x = S.realization.gaugeSystem.configurationAction γ' x := (S.realization.isLevelCompletion.configurationAction_eq γ' x).symm
    exact (congrArg K e1).trans (configEquiv_snd_fst_action_of_smoothGauge hS hY hsm x)

set_option maxHeartbeats 1600000 in
theorem configEquiv_snd_snd_action [Fact ContinuousExtensionProperties] [Fact ScaledSystemValid] [Fact FibreAlgebraOperationsContinuousLinear] [Fact PassiveBlockFibreAlgebra] [Fact GaugeGroupSurjective] [ConnectedSpace X]
    (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting} (hY : Y.IsCompatible) (γ : S.realization.gaugeGroup) (x : S.configScale.CompletedLevel (7 + 1)) :
    (Y.configEquiv (S.realization.gaugeSystem.configurationAction γ x)).2.2 = (Y.configEquiv (S.realization.gaugeSystem.configurationAction γ (Y.configEquiv.symm (0, 0, (Y.configEquiv x).2.2)))).2.2 := by
  have hGr : GaugeGroupSurjective := @Fact.out GaugeGroupSurjective _
  obtain ⟨hg1, -, hg3⟩ := hGr X 𝒜 ‹_› r s s₁ V V₁ W S hS Y hY
  let K : S.configScale.CompletedLevel (7 + 1) →L[ℝ] Y.passivePositiveScale.CompletedLevel (7 + 1) :=
    ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L Y.configEquiv.toContinuousLinearMap
  let J : S.configScale.CompletedLevel (7 + 1) →L[ℝ] S.configScale.CompletedLevel (7 + 1) := Y.configEquiv.symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.inr ℝ (S.subConfigScale.CompletedLevel (7 + 1)) (Y.oneFormScale.CompletedLevel (7 + 1) × Y.passivePositiveScale.CompletedLevel (7 + 1)) ∘L
      ContinuousLinearMap.inr ℝ (Y.oneFormScale.CompletedLevel (7 + 1)) (Y.passivePositiveScale.CompletedLevel (7 + 1))) ∘L K
  have key := hg3 (S.configScale.CompletedLevel (7 + 1) →L[ℝ] Y.passivePositiveScale.CompletedLevel (7 + 1))
    (fun v => K ∘L S.algebraScale.bilinearExtension S.configScale S.configScale (7 + 2) (7 + 1) (7 + 1) S.realization.scaledSystem.configRep v) (fun v => (K ∘L S.algebraScale.bilinearExtension S.configScale S.configScale (7 + 2) (7 + 1) (7 + 1) S.realization.scaledSystem.configRep v) ∘L J)
    (continuous_const.clm_comp (S.algebraScale.bilinearExtension S.configScale S.configScale (7 + 2) (7 + 1) (7 + 1) S.realization.scaledSystem.configRep).continuous)
    ((continuous_const.clm_comp (S.algebraScale.bilinearExtension S.configScale S.configScale (7 + 2) (7 + 1) (7 + 1) S.realization.scaledSystem.configRep).continuous).clm_comp continuous_const)
    (fun g w γ' hg hw hγ' => ?_) γ
  · calc (Y.configEquiv (S.realization.gaugeSystem.configurationAction γ x)).2.2 = K (S.algebraScale.bilinearExtension S.configScale S.configScale (7 + 2) (7 + 1) (7 + 1) S.realization.scaledSystem.configRep (S.realization.groupToAlgebra γ) x) := by rw [S.realization.isLevelCompletion.configurationAction_eq]; rfl
      _ = K (S.algebraScale.bilinearExtension S.configScale S.configScale (7 + 2) (7 + 1) (7 + 1) S.realization.scaledSystem.configRep (S.realization.groupToAlgebra γ) (J x)) :=
          congrArg (fun L : S.configScale.CompletedLevel (7 + 1) →L[ℝ] Y.passivePositiveScale.CompletedLevel (7 + 1) => L x) key
      _ = (Y.configEquiv (S.realization.gaugeSystem.configurationAction γ (Y.configEquiv.symm (0, 0, (Y.configEquiv x).2.2)))).2.2 := by rw [S.realization.isLevelCompletion.configurationAction_eq]; rfl
  · obtain ⟨γ₁', hγ₁'⟩ := hg1 γ'
    obtain ⟨w₁, hsm⟩ := exists_smoothGaugeWithRestriction hS hY hg hw hγ' hγ₁'
    refine ContinuousLinearMap.ext fun x => ?_
    show K (S.algebraScale.bilinearExtension S.configScale S.configScale (7 + 2) (7 + 1) (7 + 1) S.realization.scaledSystem.configRep (S.realization.groupToAlgebra γ') x) = K (S.algebraScale.bilinearExtension S.configScale S.configScale (7 + 2) (7 + 1) (7 + 1) S.realization.scaledSystem.configRep (S.realization.groupToAlgebra γ') (J x))
    have e1 : ∀ x, S.algebraScale.bilinearExtension S.configScale S.configScale (7 + 2) (7 + 1) (7 + 1) S.realization.scaledSystem.configRep (S.realization.groupToAlgebra γ') x = S.realization.gaugeSystem.configurationAction γ' x := fun x => (S.realization.isLevelCompletion.configurationAction_eq γ' x).symm
    exact (congrArg K (e1 x)).trans ((configEquiv_snd_snd_action_of_smoothGauge hS hY hsm x).trans (congrArg K (e1 (J x))).symm)

end GaugeActionRestriction
end MonopoleEquations
