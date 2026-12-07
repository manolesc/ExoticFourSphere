import MonopoleEquations.BubbleTreeModels.VertexPairingConvergenceAtBubble
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

theorem tendstoSampleFunctionals [Fact TendstoIntegralOfContinuousConvergence] [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] [Fact IntegralPropertiesHold]
    [Fact AtlasPropertiesHold] [Fact LeftRightMulIsDoubleCover] [Fact BlowUpFrameTendstoFlat] : TendstoSampleFunctionals := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hset p ε₀ k C ι l z χ T S g m lam ch zv gv hAC σ hσ as
    θ θ₀ hΘ hgood hwt j c hc
  have h𝒜 : 𝒜.IsAdmissible := (Fact.out (p := AtlasPropertiesHold)) 𝒜
  cases c with
  | chartPairing a φ v => exact SampleFunctionalConvergence.tendsto_evalSampleFunctional_chartPairing h𝒜 hset.isAdmissible hset.hasConvexCharts hAC C hΘ hgood hwt j a hc v
  | vertexPairing i φ v =>
    cases hi : as i with
    | none => exact SampleFunctionalConvergence.tendsto_evalSampleFunctional_vertexPairing_of_eq_none h𝒜 hset.isAdmissible hset.hasConvexCharts hAC C hΘ hgood hwt j i hi hc v
    | some w => exact SampleFunctionalConvergence.tendsto_evalSampleFunctional_vertexPairing_of_eq_some h𝒜 hset.isAdmissible hset.hasConvexCharts hAC C hΘ hgood hwt j i hi hc v
  | fstCoord q =>
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have h := ((hAC.tendsto_changeCharts (𝒜.chartIndex x)).tendsto_base_sections j).2
    simpa [BubbleTree.evalSampleFunctional, BubbleTree.ofStabilizedConfiguration, BubbleTree.changeCharts, Function.comp_def] using
      (((EuclideanSpace.proj q).continuous.comp continuous_fst).tendsto _).comp h
  | sndCoord q =>
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have h := ((hAC.tendsto_changeCharts (𝒜.chartIndex x)).tendsto_base_sections j).2
    simpa [BubbleTree.evalSampleFunctional, BubbleTree.ofStabilizedConfiguration, BubbleTree.changeCharts, Function.comp_def] using
      (((EuclideanSpace.proj q).continuous.comp continuous_snd).tendsto _).comp h

instance instFactConvergenceOfParallelTransport
    [Fact TendstoIntegralOfContinuousConvergence] [Fact SegmentParallelTransportProperties] [Fact SegmentTransportProperties] [Fact FieldStrengthPullbackNaturality] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] [Fact LeftRightMulIsDoubleCover]
    [Fact BlowUpFrameTendstoFlat] : Fact TendstoSampleFunctionals := ⟨tendstoSampleFunctionals⟩

end MonopoleEquations
