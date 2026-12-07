import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations

structure AdmissibleMetricPathWithCutoff {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {ι : Type} (F : LocalFrameSystem X ι) (Ω : Set X)
    (f ρ τ : ℝ → X → ℝ) (C R η : ℝ) : Prop extends AdmissibleMetricPath F Ω f ρ τ C R η where
  exists_depth_nonneg : ∀ s ∈ Icc (0 : ℝ) 1, ∃ p, 0 ≤ τ s p
  cutoff_bounds_support_eq_one : ∀ s, (∀ p, 0 ≤ ρ s p ∧ ρ s p ≤ 1) ∧ tsupport (ρ s) ⊆ Ω ∧ ∀ p, -1 ≤ τ s p → ρ s p = 1

def AdmissibleMetricPathRealizable : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {ι : Type} (F : LocalFrameSystem X ι) (Ω : Set X)
    (f ρ τ : ℝ → X → ℝ) (C R η : ℝ),
  AdmissibleMetricPathWithCutoff F Ω f ρ τ C R η → ∃ (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (S : ℝ → ConformalStructureData B),
    ControlledStructureFamily S Ω (2 * C ^ 2) R η ∧ RealizesFrameSystem F Ω B (fun s => (S s).metric) ∧
    ∀ s, (S s).conformalFactor = f s ∧ (S s).cutoff = ρ s ∧ (S s).depth = τ s

end MonopoleEquations
