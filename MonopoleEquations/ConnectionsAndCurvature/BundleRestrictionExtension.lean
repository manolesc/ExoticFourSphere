import MonopoleEquations.ConnectionsAndCurvature.MergedBundle
open scoped Quaternion ContDiff Topology RealInnerProductSpace Manifold
noncomputable section
namespace MonopoleEquations
open BundleRestriction

theorem bundlesRestrictAndExtend_holds : BundlesRestrictAndExtend := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P s' V' _ _ _ P' σ ι ρ hV _ hS
  refine ⟨fun B => ⟨restrictBundle hS B, fun _ _ _ => rfl⟩,
    fun B' hT => ⟨extendBundleByOne hV B' hT, isRestriction_extendBundleByOne hS hV B' hT, hasCocycleDefectIn_one_extendBundleByOne hV B' hT, extendBundleByOne_liftedTransition_eq_one_of_not_mem_range hV B' hT⟩,
    fun B B' h => ⟨fun M => ⟨restrictMetric h M, rfl⟩, fun M' => ⟨extendMetric h M', rfl⟩, hasCocycleDefectIn_one_of_isRestriction h,
      fun _ _ h₁ hO => gaugeEquivalentOffFinite_of_isRestriction h h₁ hO,
      fun B₁' hO => ⟨mergedBundle hS h B₁' hO, isRestriction_mergedBundle hS h hO, gaugeEquivalentOffFinite_mergedBundle hS h hO, mergedBundle_liftedTransition_of_not_mem_range hS h hO⟩⟩⟩

instance instFactBundlesRestrictAndExtend : Fact BundlesRestrictAndExtend := ⟨bundlesRestrictAndExtend_holds⟩

end MonopoleEquations
