import MonopoleEquations.BubbleTreeModels.BubbleTreeIsomorphism
import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SmoothCutoffsAndInvariantMeasures

theorem invariantMeasure_isInvariant_and_isProbabilityMeasure (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [Nonempty G] [MeasurableSpace G] [BorelSpace G] :
    (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)).IsHaarMeasure ∧
      IsProbabilityMeasure (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)) := by
  refine ⟨inferInstance, ⟨?_⟩⟩
  have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))
  simpa using h

theorem compactSpace_gaugeGroup [Fact FactorwiseNormalizeIsSmoothRetraction] (r s : ℕ) : CompactSpace (GaugeGroup r s) :=
  isCompact_iff_compactSpace.mp ((Fact.out : FactorwiseNormalizeIsSmoothRetraction) r s).1

theorem secondCountableTopology_gaugeGroup (r s : ℕ) : SecondCountableTopology (GaugeGroup r s) := inferInstance

def invariantProbabilityMeasures [Fact FactorwiseNormalizeIsSmoothRetraction] (r s : ℕ) : InvariantProbabilityMeasures r s :=
  haveI := compactSpace_gaugeGroup r s
  haveI := compactSpace_gaugeGroup 1 0
  { gaugeGroupMeasure := Measure.haarMeasure ⊤
    unitQuaternionMeasure := Measure.haarMeasure ⊤
    gaugeGroupMeasure_isInvariant_isProbability := invariantMeasure_isInvariant_and_isProbabilityMeasure (GaugeGroup r s)
    unitQuaternionMeasure_isInvariant_isProbability := invariantMeasure_isInvariant_and_isProbabilityMeasure (GaugeGroup 1 0) }

end SmoothCutoffsAndInvariantMeasures
end MonopoleEquations
