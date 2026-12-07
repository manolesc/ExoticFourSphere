import MonopoleEquations.ProductDecompositionDegree.GaugeExponentialSplitting
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations

open GaugeExponential in
theorem expMap_spec [Fact ContinuousExtensionProperties] [Fact PointEvaluationProperties] [Fact LocalOperatorsExist] [Fact FibreAlgebraOperationsContinuousLinear] [Fact FibreAlgebraGaugeGroupProperties] [Fact BundleCocyclesOrthogonal]
    [Fact HasGaugeActionLaws] [Fact ScaledSystemValid] [Fact PassiveBlockFibreAlgebra] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGlobalAxioms] : ComponentExpCompatible := by
  intro X _ _ _ _ _ _ _ 𝒜 _ r s s₁ V _ _ _ V₁ _ _ _ W _ _ _ S hS Y hY D hD ξ f
  refine ⟨?_, ?_⟩
  · apply S.reducedRealization.isLevelCompletion.val_injective
    rw [hD.val_gaugeMap_eq_projection]
    have h := reducedProjection_val_expMap_eq hS hY (Y.infinitesimalEquiv.symm (ξ, f))
    rw [Y.infinitesimalEquiv.apply_symm_apply] at h
    exact h
  · rw [hD.complementAction_eq]
    have h := splitting_action_expMap_fst_eq hS hY hD (Y.infinitesimalEquiv.symm (ξ, f))
    rw [Y.infinitesimalEquiv.apply_symm_apply] at h
    exact h

instance instFactGaugeExponential
    [Fact ContinuousExtensionProperties] [Fact PointEvaluationProperties] [Fact LocalOperatorsExist] [Fact FibreAlgebraOperationsContinuousLinear] [Fact FibreAlgebraGaugeGroupProperties] [Fact BundleCocyclesOrthogonal]
    [Fact HasGaugeActionLaws] [Fact ScaledSystemValid] [Fact PassiveBlockFibreAlgebra] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGlobalAxioms] : Fact ComponentExpCompatible :=
  ⟨expMap_spec⟩
end MonopoleEquations
