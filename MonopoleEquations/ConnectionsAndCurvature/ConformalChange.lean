import MonopoleEquations.ConnectionsAndCurvature.ConformalRescaleDivergence
import MonopoleEquations.ConnectionsAndCurvature.ConformalRescaleHomothety
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open ConformalRescaleEquations

theorem gaugeConformalChange_of_metricConformalChange [Fact MetricConformalChange] [Fact LeftRightMulIsDoubleCover] : GaugeConformalChange where
  connectionForm_conformalRescale := fun he hφ hpos _ hx i => ⟨selfDualConnectionForm_conformalRescale he hφ hpos hx i, antiSelfDualConnectionForm_conformalRescale he hφ hpos hx i⟩
  fieldStrength_conformalRescale := fun he hφ hpos _ hx hA => fieldStrength_conformalRescale_smul he hφ hpos hx hA
  chiralOperator_conformalRescale := fun hP he hφ hpos _ hx hΦ => chiralOperator_conformalRescale hP he hφ hpos hx hΦ
  antisymmetrize_divergence_conformalRescale := fun he hφ hpos _ hx => ⟨fun a ha => ⟨antisymmetrize_covariantDeriv_conformalRescale he hφ hpos hx a ha,
    divergence_conformalRescale he hφ hpos hx a ha⟩, fun B hB hs => divergence_cotangentTensor_conformalRescale he hφ hpos hx B hB hs⟩
  conformalRescale_const := fun hP he hc hs => isSolutionOn_conformalRescale_const hP he hc hs
  comp_dilation := @fun _ _ _ _ z _ he hc => isTransition_homothety z he hc

instance instFactGaugeConformalChange [Fact MetricConformalChange] [Fact LeftRightMulIsDoubleCover] :
    Fact GaugeConformalChange := ⟨gaugeConformalChange_of_metricConformalChange⟩

end MonopoleEquations
