import MonopoleEquations.BubbleTreeModels.SampleFunctionalVertexPairingBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalBounds

theorem abs_apply_le_one_of_norm_sq_le_one {N : ℕ} {x : StandardInnerSpace N} (h : ‖x‖ ^ 2 ≤ 1) (m : Fin N) : |x m| ≤ 1 := by
  have h1 : ‖x m‖ ≤ ‖x‖ := PiLp.norm_apply_le x m
  rw [Real.norm_eq_abs] at h1
  nlinarith [norm_nonneg x, abs_nonneg (x m)]

end SampleFunctionalBounds

theorem sampleFunctionalsBounded [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] [Fact LeftRightMulIsDoubleCover] : SampleFunctionalsBounded := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p C σ c R hc
  have h𝒜 : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  cases c with
  | chartPairing a φ v =>
    obtain ⟨b, hb⟩ := SampleFunctionalBounds.exists_bound_evalSampleFunctional_chartPairing h𝒜 hS.isAdmissible hS.hasConvexCharts 𝒟 p C σ a R (φ := φ) hc v
    exact ⟨b, fun ε₀ k T hT hR as θ j _ hw => hb ε₀ k T hT hR as θ j hw⟩
  | vertexPairing i φ v =>
    obtain ⟨b, hb⟩ := SampleFunctionalBounds.exists_bound_evalSampleFunctional_vertexPairing h𝒜 hS.isAdmissible hS.hasConvexCharts 𝒟 p C σ i R (φ := φ) hc v
    exact ⟨b, fun ε₀ k T hT hR as θ j hpos hw => hb ε₀ k T hT hR as θ j hpos hw⟩
  | fstCoord m =>
    refine ⟨1, fun ε₀ k T hT hR as θ j _ _ => ?_⟩
    exact SampleFunctionalBounds.abs_apply_le_one_of_norm_sq_le_one (SampleFunctionalBounds.norm_sq_components_le_one_of_isAdmissible 𝒟 T hT j).2.1 m
  | sndCoord m =>
    refine ⟨1, fun ε₀ k T hT hR as θ j _ _ => ?_⟩
    exact SampleFunctionalBounds.abs_apply_le_one_of_norm_sq_le_one (SampleFunctionalBounds.norm_sq_components_le_one_of_isAdmissible 𝒟 T hT j).2.2.1 m

instance instFactPulledCurvatureBound
    [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] [Fact LeftRightMulIsDoubleCover] : Fact SampleFunctionalsBounded :=
  ⟨sampleFunctionalsBounded⟩

end MonopoleEquations
