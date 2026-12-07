import MonopoleEquations.BubbleTreeModels.CotangentTensorMapRescaling
import MonopoleEquations.BubbleTreeModels.SegmentAvoidanceGenericity
import MonopoleEquations.BubbleTreeModels.SegmentTransportConvergence

noncomputable section
namespace MonopoleEquations

theorem segmentParallelTransport_properties [Fact SegmentTransportProperties] [Fact FactorwiseNormalizeIsSmoothRetraction] [Fact CurvatureGaugeCovariant] [Fact TendstoSmoothLocallyProperties] [Fact LeftRightMulIsDoubleCover] :
    SegmentParallelTransportProperties := by
  intro r s
  exact ⟨fun A A' x y x' y' c hA hA' h => SegmentTransportContinuity.norm_sub_segmentParallelTransport_le_and_mem_unitary A A' x y x' y' c hA hA' h,
    fun A b L x y => SegmentTransportContinuity.segmentParallelTransport_pullbackPotential_affine A b L x y,
    fun e A z lam pq y h1 h2 hz hy => SegmentTransportContinuity.coordinatePotential_rescaled_eq_pullbackPotential e A z lam pq y h1 h2 hz hy,
    fun ι l O e e' A A' g x y x₀ y₀ he' hse hsA hu hseg hx hy =>
      SegmentTransportContinuity.tendsto_mul_segmentParallelTransport_mul_star ι l O e e' A A' g x y x₀ y₀ he' hse hsA hu hseg hx hy,
    fun F hF => SegmentTransportContinuity.isOpen_and_null_compl_setOf_disjoint_segment F hF⟩

instance instFactSegmentParallelTransportProperties
    [Fact SegmentTransportProperties] [Fact FactorwiseNormalizeIsSmoothRetraction] [Fact CurvatureGaugeCovariant] [Fact TendstoSmoothLocallyProperties] [Fact LeftRightMulIsDoubleCover] :
    Fact SegmentParallelTransportProperties := ⟨segmentParallelTransport_properties⟩

end MonopoleEquations
