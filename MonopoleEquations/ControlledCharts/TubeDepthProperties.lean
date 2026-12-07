import MonopoleEquations.ControlledCharts.CompactDepthSublevelSets
open scoped ContDiff Topology
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.TubeDepthCorners

theorem tubeDepthProperties_of_depthFunctionProperties [Fact DepthFunctionProperties] : TubeDepthProperties := by
  unfold TubeDepthProperties
  filter_upwards [eventually_tubeChartFacts] with c G
  intro D
  exact ⟨fun u hu => ⟨isSmoothNear_depth G D hu, depth_nonneg G D u, exists_mem_deepLocus_of_depth_ge G D u, exists_mem_tubeDomain_of_depth_ne_zero G D u⟩,
    fun p hp => ⟨depth_tubeChart_eq_tubeLogWeight G hp, fun j => depth_neighborFace_tubeChart G hp j, fun E hne hn => depth_tubeChart_eq_zero_of_ne_neighborFace G hp E hne hn⟩,
    fun S => isCompact_setOf_depth_le G S⟩

instance instFactTubeDepthPropertiesOfDepthFunctionProperties [Fact DepthFunctionProperties] : Fact TubeDepthProperties := ⟨tubeDepthProperties_of_depthFunctionProperties⟩

end MonopoleEquations.BubbleGluing
