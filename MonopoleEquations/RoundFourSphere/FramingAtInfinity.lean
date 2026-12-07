import MonopoleEquations.RoundFourSphere.TransportFromInfinitySmoothness
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open RayTransportFromInfinity

theorem framingAtInfinityProperties_holds [Fact OrderedExponentialProperties] [Fact ParallelTransportContDiff] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] : FramingAtInfinityProperties := by
  intro r s v hv
  exact ⟨fun Y θ hθ => ⟨transportFromInfinity_mem_unitary hv hθ, tendsto_transportFromInfinity hv hθ, fun c hc => transportFromInfinity_smul_of_pos hv hθ hc,
    fun ρ => transportFromInfinity_eq_transport_mul hv hθ ρ, fun R hR => transportFromInfinity_eq hv hR⟩, contDiffOn_transportFromInfinity hv,
    fun y hy => transportFromInfinity_self hv hy, fun v' h0 h1 hI _ Y θ hθ => transportFromInfinity_of_basedIsomorphism hv hI hθ⟩

instance instFactConformalTraceAtInfinity
    [Fact OrderedExponentialProperties] [Fact ParallelTransportContDiff] [Fact SegmentTransportProperties] [Fact NegInvPullbackIsConformal] : Fact FramingAtInfinityProperties :=
  ⟨framingAtInfinityProperties_holds⟩

end MonopoleEquations
