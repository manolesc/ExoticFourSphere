import MonopoleEquations.BubbleTreeModels.VertexPairingDistBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations.MomentDistControlledDependence

theorem sampleFunctionalLocallyDistControlled [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact ExistsInvariantMeasuresAndCutoffs] : SampleFunctionalLocallyDistControlled := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ε₀ k C d D B₀ n par ch g z pt att vx χ0 χv hε hF hadm
    x₀ hx₀ σ hσ as j c hc K hK hKp
  have hPC : SegmentParallelTransportProperties := Fact.out
  have hPA : SegmentTransportProperties := Fact.out
  have hH : ExistsInvariantMeasuresAndCutoffs := Fact.out
  cases c with
  | chartPairing a φ v =>
    obtain ⟨U, hU, L, h⟩ := exists_nhds_abs_evalSampleFunctional_chartPairing_sub_le hS hPC hPA hH p C hF hadm hx₀ σ as j a hc v
    exact ⟨U, hU, L, fun x hx x' hx' θ _ => h x hx x' hx' θ⟩
  | vertexPairing i φ v =>
    cases hi : as i with
    | none => exact exists_nhds_abs_evalSampleFunctional_vertexPairing_sub_le hS hPC hPA hH p C hF hadm hx₀ σ as j i hi hc v hK
    | some w0 => exact exists_dist_evalSampleFunctional_vertexPairing_le hS hPC hPA hH p C hF hadm hx₀ σ as j i w0 hi hc v hK
  | fstCoord m =>
    obtain ⟨U, hU, L, h⟩ := exists_nhds_abs_evalSampleFunctional_fst_snd_sub_le (𝒟 := 𝒟) (ε₀ := ε₀) p C hF x₀ σ as j _ m (Or.inl rfl)
    exact ⟨U, hU, L, fun x hx x' hx' θ _ _ _ => h x hx x' hx' θ⟩
  | sndCoord m =>
    obtain ⟨U, hU, L, h⟩ := exists_nhds_abs_evalSampleFunctional_fst_snd_sub_le (𝒟 := 𝒟) (ε₀ := ε₀) p C hF x₀ σ as j _ m (Or.inr rfl)
    exact ⟨U, hU, L, fun x hx x' hx' θ _ _ _ => h x hx x' hx' θ⟩

end MonopoleEquations.MomentDistControlledDependence
