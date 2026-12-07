import MonopoleEquations.RoundFourSphere.WeightedSectionChiralOperator
import MonopoleEquations.RoundFourSphere.CovariantDerivativeInversion
import MonopoleEquations.RoundFourSphere.SelfDualCurvatureInversion
import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
import MonopoleEquations.BubblingCompactness.GaugeCovariance
import MonopoleEquations.BubblingCompactness.InversionPullbackConformality
import MonopoleEquations.BubblingCompactness.FieldStrengthPullbackNaturality
open scoped ContDiff Topology RealInnerProductSpace Quaternion
noncomputable section
namespace MonopoleEquations
open InversionCovariance

theorem chiralOperatorConformalCovariance_of_weightedSectionCalculus [Fact DecayingSubharmonicSectionVanishes] [Fact WeightedSectionCalculus] : ChiralOperatorConformalCovariance := by
  intro r s V _ _ _ P τ hP v hv
  have hT := isTransition_stereographicSphere_quaternionNegInv hv.isClutchingMap
  exact ⟨⟨hT.contDiffOn, hT.mem_unitary⟩, fun y hy => fderiv_quaternionNegInv_eq_smul_frameChange v.clutchingMap hy, fun ψ ψ1 h => isWeightedSection_chiralOperatorAdjoint hP hv ψ ψ1 h,
    fun χ χ1 h => isWeightedSection_chiralOperator hP hv χ χ1 h, fun χ hχ hD => eq_zero_of_chiralOperator_eq_zero hP hv χ hχ hD,
    fun ξ ξ1 h => isAdjointOneForm_covariantDeriv hv ξ ξ1 h, fun a a1 h hd => codiffSelfDualOperator_snd_potentialAtInfinity_eq_zero hv a a1 h hd⟩

instance instFactChiralOperatorConformalCovariance [Fact DecayingSubharmonicSectionVanishes] [Fact WeightedSectionCalculus] : Fact ChiralOperatorConformalCovariance := ⟨chiralOperatorConformalCovariance_of_weightedSectionCalculus⟩

end MonopoleEquations
