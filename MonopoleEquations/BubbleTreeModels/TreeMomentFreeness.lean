import MonopoleEquations.BubbleTreeModels.DiscreteStabilizerMomentFunctional
import MonopoleEquations.BubbleTreeModels.FrameChangeSampleFunctional
open scoped ContDiff Topology RealInnerProductSpace ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

theorem existsFreeMomentFunctional_holds [Fact ExistsNonzeroWeightInjectiveSamples] [Fact SampleEqualityFromAutomorphism] [Fact AutomorphismActionFinite] [Fact ChangeChartsAdmissible] [Fact ContinuousWeightDensityOnTree]
    [Fact ClosedBallsNoOneParameterOrbits] [Fact MomentsHaveDiscreteStabilizer] [Fact SegmentTransportProperties] : ExistsFreeMomentFunctional := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ε₀ k C H hε T hT hF
  obtain ⟨ch, R, hch, hR, θ₀, hθ₀, hwt0, L, col, hcol, hinj⟩ :=
    (Fact.out : ExistsNonzeroWeightInjectiveSamples) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C H hε T hT
  have hT' := (Fact.out : ChangeChartsAdmissible) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C H hε T hT ch hch
  obtain ⟨Γ, hΓ, hΓaut⟩ :=
    (Fact.out : AutomorphismActionFinite) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C H hε (T.changeCharts ch) hT' hF
  have hσ : (T.toShape ch R).IsAdmissible := ⟨hR, fun i j h => ⟨(hT.parent_lt_and_basePoint_eq i j h).1, (hch i).2 j h⟩⟩
  have htc := (Fact.out : ContinuousWeightDensityOnTree) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C T hε hT (T.toShape ch R) hσ
  refine PositiveScaleParameterMeasure.exists_index_momentFunctional_hasDiscreteStabilizer 𝒟.metric C H ε₀ T (T.toShape ch R) hσ some θ₀ hθ₀ hwt0 L col hcol hinj Γ hΓ
    ?_ ?_ ?_ ?_ ?_
  · intro as θ hθ hco
    obtain ⟨⟨K, hKc, hKpos, hKw⟩, -, -, -⟩ := htc as
    have hθP : ∀ i, 0 < (θ.2 i).2.1 :=
      hKpos θ (closure_minimal (fun θ' h => hKw θ' h.1 h.2) hKc.isClosed hθ)
    obtain ⟨β, h, w, u, hiso, hcolEq⟩ := (Fact.out : SampleEqualityFromAutomorphism) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C H hε T hT ch R
      hch hR θ₀ θ as hθ₀ hθP hwt0 hθ hco
    obtain ⟨g, hg, hfr⟩ := hΓaut β h w u hiso
    refine ⟨g, hg, fun j l => ?_⟩
    rw [hcolEq (fun i => ∑ j, g.entry i j • T.baseComponent j) (fun i v => ∑ j, g.entry i j • T.bubbleComponent j v) hfr j (col l)]
    exact FrameChangeLinearity.evalSampleFunctional_reframe_eq_sum hS.isAdmissible hS.hasConvexCharts T hT g 𝒟.metric C (T.toShape ch R) some θ₀ hwt0 j (col l) (hcol l)
  · intro as
    obtain ⟨⟨K, hKc, hKpos, hKw⟩, -, -, -⟩ := htc as
    exact ⟨K, hKc, fun θ h => hKpos θ h, hKw⟩
  · intro as; exact (htc as).2.1
  · intro as; exact (htc as).2.2.1
  · intro as θ hθ hcl
    exact ⟨fun c hc => ((htc as).2.2.2 θ hθ hcl).1 c hc, fun j l => ((htc as).2.2.2 θ hθ hcl).2 j (col l) (hcol l)⟩

instance instFactTreeMomentFreeness
    [Fact ExistsNonzeroWeightInjectiveSamples] [Fact SampleEqualityFromAutomorphism] [Fact AutomorphismActionFinite] [Fact ChangeChartsAdmissible] [Fact ContinuousWeightDensityOnTree]
    [Fact ClosedBallsNoOneParameterOrbits] [Fact MomentsHaveDiscreteStabilizer] [Fact SegmentTransportProperties] : Fact ExistsFreeMomentFunctional := ⟨existsFreeMomentFunctional_holds⟩

end MonopoleEquations
