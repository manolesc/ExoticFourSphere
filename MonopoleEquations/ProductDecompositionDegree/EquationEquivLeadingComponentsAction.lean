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
theorem equationEquiv_fst_action [Fact ContinuousExtensionProperties] [Fact ScaledSystemValid] [Fact FibreAlgebraOperationsContinuousLinear] [Fact PassiveBlockFibreAlgebra] [Fact GaugeGroupSurjective] [ConnectedSpace X]
    (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting} (hY : Y.IsCompatible) (γ : S.realization.gaugeGroup) {γ₁ : S.reducedRealization.gaugeGroup}
    (hγ₁ : S.reducedRealization.gaugeGroupValue γ₁ = Y.algebraRestriction (S.realization.groupToAlgebra γ)) (y : S.equationScale.CompletedLevel 7) :
    (Y.equationEquiv (S.realization.gaugeSystem.equationAction γ y)).1 = S.reducedRealization.gaugeSystem.equationAction γ₁ (Y.equationEquiv y).1 := by
  have hGr : GaugeGroupSurjective := @Fact.out GaugeGroupSurjective _
  obtain ⟨hg1, -, hg3⟩ := hGr X 𝒜 ‹_› r s s₁ V V₁ W S hS Y hY
  let K : S.equationScale.CompletedLevel 7 →L[ℝ] S.subEquationScale.CompletedLevel 7 := ContinuousLinearMap.fst ℝ _ _ ∘L Y.equationEquiv.toContinuousLinearMap
  have key := hg3 (S.equationScale.CompletedLevel 7 →L[ℝ] S.subEquationScale.CompletedLevel 7)
    (fun v => K ∘L S.algebraScale.bilinearExtension S.equationScale S.equationScale (7 + 2) 7 7 S.realization.scaledSystem.equationRep v) (fun v => S.subAlgebraScale.bilinearExtension S.subEquationScale S.subEquationScale (7 + 2) 7 7 S.reducedRealization.scaledSystem.equationRep (Y.algebraRestriction v) ∘L K)
    (continuous_const.clm_comp (S.algebraScale.bilinearExtension S.equationScale S.equationScale (7 + 2) 7 7 S.realization.scaledSystem.equationRep).continuous)
    (((S.subAlgebraScale.bilinearExtension S.subEquationScale S.subEquationScale (7 + 2) 7 7 S.reducedRealization.scaledSystem.equationRep).continuous.comp Y.algebraRestriction.continuous).clm_comp continuous_const) (fun g w γ' hg hw hγ' => ?_) γ
  · calc (Y.equationEquiv (S.realization.gaugeSystem.equationAction γ y)).1 = K (S.algebraScale.bilinearExtension S.equationScale S.equationScale (7 + 2) 7 7 S.realization.scaledSystem.equationRep (S.realization.groupToAlgebra γ) y) := by rw [S.realization.isLevelCompletion.equationAction_eq]; rfl
      _ = S.subAlgebraScale.bilinearExtension S.subEquationScale S.subEquationScale (7 + 2) 7 7 S.reducedRealization.scaledSystem.equationRep (Y.algebraRestriction (S.realization.groupToAlgebra γ)) (K y) :=
          congrArg (fun L : S.equationScale.CompletedLevel 7 →L[ℝ] S.subEquationScale.CompletedLevel 7 => L y) key
      _ = S.reducedRealization.gaugeSystem.equationAction γ₁ (Y.equationEquiv y).1 := by rw [S.reducedRealization.isLevelCompletion.equationAction_eq, hγ₁]; rfl
  · obtain ⟨γ₁', hγ₁'⟩ := hg1 γ'
    obtain ⟨w₁, hsm⟩ := exists_smoothGaugeWithRestriction hS hY hg hw hγ' hγ₁'
    refine ContinuousLinearMap.ext fun y => ?_
    show K (S.algebraScale.bilinearExtension S.equationScale S.equationScale (7 + 2) 7 7 S.realization.scaledSystem.equationRep (S.realization.groupToAlgebra γ') y) = S.subAlgebraScale.bilinearExtension S.subEquationScale S.subEquationScale (7 + 2) 7 7 S.reducedRealization.scaledSystem.equationRep (Y.algebraRestriction (S.realization.groupToAlgebra γ')) (K y)
    have e1 : S.algebraScale.bilinearExtension S.equationScale S.equationScale (7 + 2) 7 7 S.realization.scaledSystem.equationRep (S.realization.groupToAlgebra γ') y = S.realization.gaugeSystem.equationAction γ' y := (S.realization.isLevelCompletion.equationAction_eq γ' y).symm
    have e2 : S.subAlgebraScale.bilinearExtension S.subEquationScale S.subEquationScale (7 + 2) 7 7 S.reducedRealization.scaledSystem.equationRep (Y.algebraRestriction (S.realization.groupToAlgebra γ')) (K y) = S.reducedRealization.gaugeSystem.equationAction γ₁' (K y) :=
      (congrArg (fun v => S.subAlgebraScale.bilinearExtension S.subEquationScale S.subEquationScale (7 + 2) 7 7 S.reducedRealization.scaledSystem.equationRep v (K y)) hγ₁').symm.trans (S.reducedRealization.isLevelCompletion.equationAction_eq γ₁' (K y)).symm
    exact (congrArg K e1).trans ((equationEquiv_fst_action_of_smoothGauge hS hY hsm y).trans e2.symm)

set_option maxHeartbeats 1600000 in
theorem equationEquiv_snd_fst_action [Fact ContinuousExtensionProperties] [Fact ScaledSystemValid] [Fact FibreAlgebraOperationsContinuousLinear] [Fact PassiveBlockFibreAlgebra] [Fact GaugeGroupSurjective] [ConnectedSpace X]
    (hS : S.IsAdmissible) {Y : S.CompletedSpaceSplitting} (hY : Y.IsCompatible) (γ : S.realization.gaugeGroup) (y : S.equationScale.CompletedLevel 7) :
    (Y.equationEquiv (S.realization.gaugeSystem.equationAction γ y)).2.1 = (Y.equationEquiv y).2.1 := by
  have hGr : GaugeGroupSurjective := @Fact.out GaugeGroupSurjective _
  obtain ⟨hg1, -, hg3⟩ := hGr X 𝒜 ‹_› r s s₁ V V₁ W S hS Y hY
  let K : S.equationScale.CompletedLevel 7 →L[ℝ] Y.selfDualFormScale.CompletedLevel 7 :=
    ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L Y.equationEquiv.toContinuousLinearMap
  have key := hg3 (S.equationScale.CompletedLevel 7 →L[ℝ] Y.selfDualFormScale.CompletedLevel 7)
    (fun v => K ∘L S.algebraScale.bilinearExtension S.equationScale S.equationScale (7 + 2) 7 7 S.realization.scaledSystem.equationRep v) (fun _ => K)
    (continuous_const.clm_comp (S.algebraScale.bilinearExtension S.equationScale S.equationScale (7 + 2) 7 7 S.realization.scaledSystem.equationRep).continuous) continuous_const (fun g w γ' hg hw hγ' => ?_) γ
  · calc (Y.equationEquiv (S.realization.gaugeSystem.equationAction γ y)).2.1 = K (S.algebraScale.bilinearExtension S.equationScale S.equationScale (7 + 2) 7 7 S.realization.scaledSystem.equationRep (S.realization.groupToAlgebra γ) y) := by rw [S.realization.isLevelCompletion.equationAction_eq]; rfl
      _ = K y := congrArg (fun L : S.equationScale.CompletedLevel 7 →L[ℝ] Y.selfDualFormScale.CompletedLevel 7 => L y) key
  · obtain ⟨γ₁', hγ₁'⟩ := hg1 γ'
    obtain ⟨w₁, hsm⟩ := exists_smoothGaugeWithRestriction hS hY hg hw hγ' hγ₁'
    refine ContinuousLinearMap.ext fun y => ?_
    show K (S.algebraScale.bilinearExtension S.equationScale S.equationScale (7 + 2) 7 7 S.realization.scaledSystem.equationRep (S.realization.groupToAlgebra γ') y) = K y
    have e1 : S.algebraScale.bilinearExtension S.equationScale S.equationScale (7 + 2) 7 7 S.realization.scaledSystem.equationRep (S.realization.groupToAlgebra γ') y = S.realization.gaugeSystem.equationAction γ' y := (S.realization.isLevelCompletion.equationAction_eq γ' y).symm
    exact (congrArg K e1).trans (equationEquiv_snd_fst_action_of_smoothGauge hS hY hsm y)

end GaugeActionRestriction
end MonopoleEquations
