import MonopoleEquations.BubbleTreeModels.FrameInvariantCoordinateDistControl
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open MonopoleEquations.MomentDistControlledDependence MonopoleEquations.CoordinateDistControl

theorem coordinateLocallyDistControlled [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] [Fact AtlasPropertiesHold] [Fact LeftRightMulIsDoubleCover] [Fact TwoChartConnectionProperties] [Fact TransportFromInfinityLocallyBounded] : MomentCoordinateLocallyDistBounded := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ε₀ k C d D B₀ n par ch g z pt att vx χ0 χv hε hF hadm
    x₀ hx₀ σ hσ as c hc K hK hKp
  let F : DistControlledTreeFamilyData B p := ⟨k, d, D, B₀, n, par, ch, g, z, pt, att, vx, χ0, χv⟩
  exact frameInvariantCoordinate_locallyDistControlled (F := F) hS ⟨hε, hF, hadm⟩ hx₀ hσ hK hKp c hc

instance instFactCoordinateLocallyDistControlled [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] [Fact AtlasPropertiesHold] [Fact LeftRightMulIsDoubleCover] [Fact TwoChartConnectionProperties] [Fact TransportFromInfinityLocallyBounded] : Fact MomentCoordinateLocallyDistBounded := ⟨coordinateLocallyDistControlled⟩

end MonopoleEquations
