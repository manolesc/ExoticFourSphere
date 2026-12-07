import MonopoleEquations.NeckMetricEstimates.ScaledBlendedMetricCoercivity
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace BubbleGluing
open ScaledChartComparisonBounds

theorem chartMetricMatrixBounds [Fact ChartMapScalarBounds] [Fact ChartCoframePotentialBounds] [Fact CoframeComplexSecondDerivCalculus] [hP : Fact ProfileJetBounds] : ChartMetricMatrixBounds := by
  intro κ A CB hCB
  filter_upwards [eventually_uniformScaledChartBounds κ A CB hCB, eventually_uniformScaledCoframeBounds κ A CB hCB, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)]
    with r hS hT hr
  exact ⟨hasUniformDerivBounds_scaledBlendedMetricMatrix hS hT hP.out hr.1 hr.2.le, fun c hc =>
    ⟨hasUniformDerivBounds_chartLogVolumeRatio hS hT hr.1 hr.2.le hCB c hc, exists_pos_mul_sq_le_inner_scaledBlendedMetricMatrix hS hT hr.1 hr.2.le hCB c hc⟩⟩

instance instFactChartMetricMatrixBounds [Fact ChartMapScalarBounds] [Fact ChartCoframePotentialBounds] [Fact CoframeComplexSecondDerivCalculus]
    [Fact ProfileJetBounds] : Fact ChartMetricMatrixBounds := ⟨chartMetricMatrixBounds⟩

end BubbleGluing
end MonopoleEquations
