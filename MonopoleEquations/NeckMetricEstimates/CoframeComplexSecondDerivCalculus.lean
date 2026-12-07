import MonopoleEquations.NeckMetricEstimates.CoframeComplexSecondDerivTransform
import MonopoleEquations.NeckMetricEstimates.CoframeComplexSecondDerivPullback
import MonopoleEquations.NeckMetricEstimates.CoframeComplexSecondDerivUniformBounds
import MonopoleEquations.NeckMetricEstimates.PotentialFrameApproxParallel

open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter

noncomputable section

namespace MonopoleEquations

open CoframeComplexSecondDeriv

theorem coframeComplexSecondDerivCalculus_holds : CoframeComplexSecondDerivCalculus where
  exists_eventuallyEq_comp := fun h hu => exists_smooth_comp_eq_of_isCoordinatePrimitive h hu
  eq_complexSecondDeriv_of_eventuallyEq_comp := fun h hut hu => eventually_coframeComplexSecondDeriv_eq_and_isCoordinatePrimitive h hut hu
  coframeComplexSecondDeriv_one := coframeComplexSecondDeriv_one
  eventuallyEq_of_eventuallyEq := fun hθ hu => coframeComplexSecondDeriv_eventuallyEq hθ hu
  selfAdjoint_and_comm_complexStructure := fun h hu => coframeComplexSecondDeriv_isSymmetric_and_comm_complexStructure h hu
  map_add := fun h hu hu' => coframeComplexSecondDeriv_add h hu hu'
  comp_binary_eq := fun h ha hb hP => coframeComplexSecondDeriv_comp_pair h ha hb hP
  pullback_comp_eq := fun hφ hφi hθ hθi hu => coframeComplexSecondDeriv_and_coframeDeriv_pullback hφ hφi hθ hθi hu
  holomorphic_coord_change := fun h h' hφ hu' hT hN hTi hcomm hr hr0 hu =>
    coframeComplexSecondDeriv_transform_of_normalizesComplexStructure h h' hφ hu' hT hN hTi hcomm hr hr0 hu
  isSmoothNear_parametric := fun hθ hu hi => isSmoothNear_parametric_coframeComplexSecondDeriv_and_coframeDeriv hθ hu hi
  hasUniformDerivBounds := fun k S w θ u c hc hθ hlow hu => hasUniformDerivBounds_coframeComplexSecondDeriv_and_deriv k S w θ u c hc hθ hlow hu
  isApproxParallelComplexStructureAt_frameOfMetric := fun c h hu hpos => isApproxParallelComplexStructureAt_frameOfMetric c h hu hpos
  log_volumeDensity_potentialFrame_sub := log_volumeDensity_potentialFrame_sub_eq_halfLogDetSub

instance instFactCoframeComplexSecondDerivCalculus : Fact CoframeComplexSecondDerivCalculus := ⟨coframeComplexSecondDerivCalculus_holds⟩

end MonopoleEquations
