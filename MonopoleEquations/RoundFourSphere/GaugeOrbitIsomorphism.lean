import MonopoleEquations.RoundFourSphere.BasedGaugeActionIsomorphism
noncomputable section
namespace MonopoleEquations
open GaugeOrbitIsomorphism

theorem antiSelfDualSystem_gauge_isomorphism [Fact ScaledSystemValid] [Fact GeometricSystemCorrespondence] [Fact LevelCompletionGaugeRegularity] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGlobalAxioms]
    [Fact ClutchedBundleFlatCorrespondence] [Fact PointEvaluationProperties] [Fact BundleCocyclesOrthogonal] [Fact FibreAlgebraOperationsContinuousLinear] [Fact ContinuousExtensionProperties] : BasedGaugeActionCompatible := by
  intro X _ _ _ _ _ _ _ T r s v hv Γ
  exact ⟨fun ξ u u' hξ h => exists_iso_of_based_gauge_action_eq hv Γ ξ u u' hξ h, fun ζ u => exists_action_expMap_toConfigCompletion_eq Γ ζ u,
    fun γ x hx => equation_action_eq_zero_of_equation_eq_zero Γ γ x hx⟩

instance instFactGaugeSystemIsomorphism
    [Fact ScaledSystemValid] [Fact GeometricSystemCorrespondence] [Fact LevelCompletionGaugeRegularity] [Fact LevelCompletionExtendsSmoothData] [Fact LevelCompletionGlobalAxioms]
    [Fact ClutchedBundleFlatCorrespondence] [Fact PointEvaluationProperties] [Fact BundleCocyclesOrthogonal] [Fact FibreAlgebraOperationsContinuousLinear] [Fact ContinuousExtensionProperties] : Fact BasedGaugeActionCompatible :=
  ⟨antiSelfDualSystem_gauge_isomorphism⟩

end MonopoleEquations
