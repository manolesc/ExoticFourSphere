import MonopoleEquations.BubbleTreeModels.PositiveScaleParameterMeasure
open scoped ContDiff Topology RealInnerProductSpace ENNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PositiveScaleParameterMeasure

theorem exists_hasDiscreteStabilizer_sum_integral_moments [Fact MomentsHaveDiscreteStabilizer] {k L : ℕ} {A Θ : Type} [Fintype A] [MeasurableSpace Θ] (μ : Measure Θ)
    (w : A → Θ → ℝ) (Xs : A → Θ → FrameSamples k L) (N : Set (FrameSamples k L)) (hN : IsCompact N) (hA : NoOneParameterOrbits N)
    (hw : ∀ a, Integrable (w a) μ) (hw0 : ∀ a θ, 0 ≤ w a θ) (hpos : ∃ a, 0 < ∫ θ, w a θ ∂μ)
    (hX : ∀ a, AEStronglyMeasurable (Xs a) μ) (hXN : ∀ a θ, w a θ ≠ 0 → Xs a θ ∈ N)
    (hint : ∀ a J, Integrable (fun θ => w a θ • FrameSamples.moments J (Xs a θ)) μ) :
    ∃ J, ∀ R : OrthogonalRep k (MomentSpaceUpToOrder k L J), (∀ g, R.toFun g = MomentSpaceUpToOrder.act g) →
      R.HasDiscreteStabilizer (∑ a, ∫ θ, w a θ • FrameSamples.moments J (Xs a θ) ∂μ) := by
  classical
  letI : MeasurableSpace A := ⊤
  have : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  let ν : Measure (A × Θ) := Measure.sum fun a => μ.map (Prod.mk a)
  have hν : ν = ∑ a, μ.map (Prod.mk a) := Measure.sum_fintype _
  let W : A × Θ → ℝ := fun p => w p.1 p.2
  let XX : A × Θ → FrameSamples k L := fun p => Xs p.1 p.2
  have hemb : ∀ a : A, MeasurableEmbedding (Prod.mk a : Θ → A × Θ) :=
    fun a => measurableEmbedding_prodMk_left a
  have hWi : Integrable W ν := by
    rw [hν, integrable_finsetSum_measure]
    intro a _
    rw [(hemb a).integrable_map_iff]
    exact hw a
  have hWint : ∫ p, W p ∂ν = ∑ a, ∫ θ, w a θ ∂μ := by
    rw [hν, integral_finsetSum_measure]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [(hemb a).integral_map]
    · intro a _
      rw [(hemb a).integrable_map_iff]
      exact hw a
  have hXm : AEStronglyMeasurable XX ν := by
    rw [aestronglyMeasurable_sum_measure_iff]
    intro a
    rw [(hemb a).aestronglyMeasurable_map_iff]
    exact hX a
  obtain ⟨J, hJ⟩ := (Fact.out : MomentsHaveDiscreteStabilizer) k L N (A × Θ) ν W XX hN hA hWi (fun p => hw0 p.1 p.2)
    (by
      rw [hWint]
      obtain ⟨a, ha⟩ := hpos
      calc (0 : ℝ) < ∫ θ, w a θ ∂μ := ha
        _ ≤ ∑ a, ∫ θ, w a θ ∂μ := Finset.single_le_sum (f := fun a => ∫ θ, w a θ ∂μ)
            (fun b _ => integral_nonneg (hw0 b)) (Finset.mem_univ a))
    hXm (fun p hp => hXN p.1 p.2 hp)
  refine ⟨J, fun R hR => ?_⟩
  have := hJ R hR
  have e : ∫ p, W p • FrameSamples.moments J (XX p) ∂ν = ∑ a, ∫ θ, w a θ • FrameSamples.moments J (Xs a θ) ∂μ := by
    rw [hν, integral_finsetSum_measure]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [(hemb a).integral_map]
    · intro a _
      rw [(hemb a).integrable_map_iff]
      exact hint a J
  rw [e] at this
  exact this

end PositiveScaleParameterMeasure
end MonopoleEquations
