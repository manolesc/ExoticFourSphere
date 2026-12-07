import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations

theorem existsRealisingBundleAndMetrics_holds [Fact ExistsFrameMetricPathOfSystem] [Fact ExistsPathWithFixedTransitions] [Fact LocalIsometryChangeOfFrames] [Fact ExistsSpinLiftOfRefinement] : ExistsRealisingBundleAndMetrics := by
  have hA := @Fact.out ExistsFrameMetricPathOfSystem _
  have hB := @Fact.out ExistsPathWithFixedTransitions _
  have hC := @Fact.out LocalIsometryChangeOfFrames _
  have hD := @Fact.out ExistsSpinLiftOfRefinement _
  intro X _ _ _ _ _ ι F Ω P k1 k2 hc
  obtain ⟨𝒜, G, hsm, hnice, hloc⟩ := hA F Ω hc
  obtain ⟨G', hsm', hO, hfr⟩ := hB G Ω hsm hnice
  have hn0 : (G' 0).HasOrientedNormalizingTransitionsOn Ω := by
    intro a b x hx
    rw [hO 0]
    exact hnice 0 a b x hx
  have hO' : ∀ s, (G' s).transitionRotation = (G' 0).transitionRotation := fun s => by rw [hO s, hO 0]
  obtain ⟨𝒜', B, M, hd, ht, hN, hp, hst, hl⟩ := hD G' Ω P k1 k2 hsm' hn0 hO'
  refine ⟨𝒜', B, M, ⟨hd, ht, hN, hp, hst, ?_⟩⟩
  intro s hs i
  obtain ⟨O, hO1⟩ := hloc s i
  obtain ⟨O', hO2⟩ := hC (G s) (G' s) Ω (hfr s hs) _ _ _ O hO1
  exact hl s _ _ _ O' hO2

instance instFactStructureEquation
    [Fact ExistsFrameMetricPathOfSystem] [Fact ExistsPathWithFixedTransitions] [Fact LocalIsometryChangeOfFrames] [Fact ExistsSpinLiftOfRefinement] : Fact ExistsRealisingBundleAndMetrics :=
  ⟨existsRealisingBundleAndMetrics_holds⟩

end MonopoleEquations
