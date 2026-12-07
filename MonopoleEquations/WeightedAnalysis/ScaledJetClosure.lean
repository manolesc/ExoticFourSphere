import MonopoleEquations.WeightedAnalysis.WeightedIntegralAwayFromOrigin
open scoped Topology ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex

theorem scaledJetCharacterization_holds [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] : ScaledJetCharacterization := by
  intro W _ _ _ k
  exact ⟨fun a => PuncturedPlaneJetWeights.exists_scaledJetNormSq_rpow_weight_bounds_near_origin W k a, PuncturedPlaneJetWeights.exists_weightedL2BoundAwayFromOrigin_of_isRapidlyDecaying W k,
    fun p d hpd => PuncturedPlaneJetWeights.integral_weightedNormIntegrand_away_from_origin_le_sum W k p d hpd⟩

instance instFactScaledJetClosure [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus]
    [Fact WeightClassProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] : Fact ScaledJetCharacterization :=
  ⟨scaledJetCharacterization_holds⟩

end MonopoleEquations
