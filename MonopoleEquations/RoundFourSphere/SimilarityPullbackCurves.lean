import MonopoleEquations.RoundFourSphere.TransformedConnectionAtInfinity
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

theorem similarityPullbackCurves [Fact OrderedExponentialProperties] [Fact ParallelTransportContDiff] [Fact SegmentTransportProperties] [Fact SimilarityPullbackLaws] [Fact FramingAtInfinityProperties]
    [Fact NegInvPullbackIsConformal] [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality] : SimilarityPullbackCurves := by
  intro r s v hv
  refine ⟨1 / 4, by norm_num, ?_⟩
  intro c q hc hq hc0 hq0 hb
  have H : SimilarityTransformedPotential.IsSmallSmoothPath c q := ⟨hc, hq, hb⟩
  refine ⟨SimilarityTransformedPotential.transformedConnection v c q, fun t y => SimilarityTransformedPotential.segmentTransport v c q (t, y), ?_, fun t =>
    ⟨SimilarityTransformedPotential.isSmoothUnitaryOn_segmentTransport hv H t univ, rfl, fun Y θ hθ => SimilarityTransformedPotential.transformedConnection_transportFromInfinity hv H t Y θ hθ⟩⟩
  exact ⟨SimilarityTransformedPotential.transformedConnection_zero hv H hc0 hq0, fun t => ⟨SimilarityTransformedPotential.transformedConnection_isSmoothAntiSelfDual hv H t, rfl⟩, SimilarityTransformedPotential.contDiff_transformedPotential_uncurry hv H,
    SimilarityTransformedPotential.contDiff_uncurry_transformedPotentialAtInfinity hv H⟩

instance instFactSimilarityPullbackCurves
    [Fact OrderedExponentialProperties] [Fact ParallelTransportContDiff] [Fact SegmentTransportProperties] [Fact SimilarityPullbackLaws] [Fact FramingAtInfinityProperties]
    [Fact NegInvPullbackIsConformal] [Fact CurvatureGaugeCovariant] [Fact FieldStrengthPullbackNaturality] : Fact SimilarityPullbackCurves := ⟨similarityPullbackCurves⟩

end MonopoleEquations
