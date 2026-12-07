import MonopoleEquations.BubbleTreeModels.SummedIntegralMomentStabilizer
open scoped ContDiff Topology RealInnerProductSpace ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
set_option synthInstance.maxHeartbeats 400000
namespace MonopoleEquations
namespace PositiveScaleParameterMeasure

theorem continuous_moments {k L : ℕ} (J : ℕ) : Continuous (FrameSamples.moments (r := k) (L := L) J) := by
  unfold FrameSamples.moments
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun I => ?_)
  exact continuous_finset_prod _ fun i _ => (continuous_apply _).comp (PiLp.continuous_ofLp 2 _)

theorem continuousOn_toLp {Θ ι : Type} [TopologicalSpace Θ] [Fintype ι] {f : Θ → ι → ℝ} {Z : Set Θ}
    (h : ∀ i, ContinuousOn (fun θ => f θ i) Z) : ContinuousOn (fun θ => (WithLp.toLp 2 (f θ) : EuclideanSpace ℝ ι)) Z :=
  (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr h)

theorem integrable_indicator_of_continuousOn_of_bounded {Θ E : Type} [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    (μ : Measure Θ) (G K : Set Θ) (hG : IsOpen G) (hGK : G ⊆ K) (hKm : MeasurableSet K) (hK : μ K < ⊤)
    (f : Θ → E) (hf : ContinuousOn f G) (b : ℝ) (hb0 : 0 ≤ b) (hb : ∀ θ ∈ G, ‖f θ‖ ≤ b) :
    Integrable (G.indicator f) μ := by
  have hm : AEStronglyMeasurable (G.indicator f) μ :=
    (aestronglyMeasurable_indicator_iff hG.measurableSet).mpr (hf.aestronglyMeasurable hG.measurableSet)
  refine Integrable.mono' (g := K.indicator fun _ => b) ?_ hm (Eventually.of_forall fun θ => ?_)
  · exact (integrable_indicator_iff hKm).mpr (integrableOn_const (C := b) hK.ne)
  · by_cases h : θ ∈ G
    · rw [indicator_of_mem h, indicator_of_mem (hGK h)]; exact hb θ h
    · rw [indicator_of_notMem h, norm_zero]
      by_cases h' : θ ∈ K
      · rw [indicator_of_mem h']; exact hb0
      · rw [indicator_of_notMem h']

end PositiveScaleParameterMeasure
end MonopoleEquations
