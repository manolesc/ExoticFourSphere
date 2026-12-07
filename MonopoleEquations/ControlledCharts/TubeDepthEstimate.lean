import MonopoleEquations.ControlledCharts.TubeDepthEstimates
import MonopoleEquations.ControlledCharts.NeighbourDepthControl
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

theorem tubeDepthEstimate [Fact DepthFunctionProperties] : TubeDepthEstimate := by
  filter_upwards [MonopoleEquations.TubeDepthComparison.eventually_tubeDepthHypotheses] with c G
  exact ⟨2 * c.initialDepth + 2, fun D p hp =>
    ⟨MonopoleEquations.TubeDepthComparison.abs_depth_sub_max_tubeLogWeight_le G hp, fun j => MonopoleEquations.TubeDepthComparison.abs_depth_neighborFace_sub_neighbourDepth_le G hp j⟩⟩

instance instFactTubeDepthEstimate [Fact DepthFunctionProperties] : Fact TubeDepthEstimate := ⟨tubeDepthEstimate⟩

end MonopoleEquations.BubbleGluing
