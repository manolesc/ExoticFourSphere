import MonopoleEquations.NeckMetricEstimates.DiagonalGaugeRefinement
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations

namespace SpinCocycleLift

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

section
variable {𝒜 : FiniteAtlas X} (N : Fin 4 → Set (RealFourSpace →L[ℝ] RealFourSpace)) (Oo : Fin 𝒜.numCharts → Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace))

def liftingChartIndex (a b : Fin 𝒜.numCharts) (x : RealFourSpace) : Fin 4 := by
  classical exact if h : ∃ i, Oo a b x ∈ N i then h.choose else 0

theorem liftingChartIndex_spec {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (h : ∃ i, Oo a b x ∈ N i) : Oo a b x ∈ N (liftingChartIndex N Oo a b x) := by
  classical
  unfold liftingChartIndex
  rw [dif_pos h]
  exact h.choose_spec

def liftingChartNeighborhood (a b : Fin 𝒜.numCharts) (x : RealFourSpace) : Set RealFourSpace := 𝒜.overlap a b ∩ (Oo a b) ⁻¹' N (liftingChartIndex N Oo a b x)

theorem liftingChartNeighborhood_mem_nhds (hN : ∀ i, IsOpen (N i)) {a b : Fin 𝒜.numCharts} (hO : ContinuousOn (Oo a b) (𝒜.overlap a b))
    (hov : IsOpen (𝒜.overlap a b)) {x : RealFourSpace} (hx : x ∈ 𝒜.overlap a b) (hc : ∃ i, Oo a b x ∈ N i) :
    liftingChartNeighborhood N Oo a b x ∈ 𝓝 x :=
  (hO.isOpen_inter_preimage hov (hN _)).mem_nhds ⟨hx, liftingChartIndex_spec N Oo hc⟩

def IsLiftingRefinement (𝒜' : FiniteAtlas X) (σ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts) (idx : Fin 𝒜'.numCharts → Fin 𝒜'.numCharts → Fin 4) : Prop :=
  𝒜'.Refines 𝒜 σ ∧ ∀ j l, ∀ y ∈ 𝒜'.overlap j l, Oo (σ j) (σ l) y ∈ N (idx j l)
end

theorem refines_trans {𝒜 𝒜1 𝒜2 : FiniteAtlas X} {τ : Fin 𝒜1.numCharts → Fin 𝒜.numCharts} {τ2 : Fin 𝒜2.numCharts → Fin 𝒜1.numCharts}
    (hR : 𝒜1.Refines 𝒜 τ) (hR2 : 𝒜2.Refines 𝒜1 τ2) : 𝒜2.Refines 𝒜 (τ ∘ τ2) := fun j =>
  ⟨(hR2 j).1.trans (hR (τ2 j)).1, (hR2 j).2.1.trans (hR (τ2 j)).2.1,
    (hR2 j).2.2.trans (hR (τ2 j)).2.2⟩

theorem exists_isLiftingRefinement_convex [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X]
    {𝒜 : FiniteAtlas X} (N : Fin 4 → Set (RealFourSpace →L[ℝ] RealFourSpace)) (Oo : Fin 𝒜.numCharts → Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace))
    (hN : ∀ i, IsOpen (N i)) (hO : ∀ a b, ContinuousOn (Oo a b) (𝒜.overlap a b))
    (hov : ∀ a b, IsOpen (𝒜.overlap a b)) (hc : ∀ a b, ∀ x ∈ 𝒜.overlap a b, ∃ i, Oo a b x ∈ N i) :
    ∃ (𝒜' : FiniteAtlas X) (σ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts) (idx : Fin 𝒜'.numCharts → Fin 𝒜'.numCharts → Fin 4),
      IsLiftingRefinement N Oo 𝒜' σ idx ∧ ∀ j, Convex ℝ (𝒜'.chartTarget j) := by
  obtain ⟨𝒜1, τ, hR, hs⟩ := (@Fact.out ExistsRefinementSmallOverlaps _) 𝒜 (liftingChartNeighborhood N Oo)
    (fun a b x hx => liftingChartNeighborhood_mem_nhds N Oo hN (hO a b) (hov a b) hx (hc a b x hx))
  have hs' : ∀ j l, ∃ x, 𝒜1.overlap j l ⊆ liftingChartNeighborhood N Oo (τ j) (τ l) x := by
    intro j l
    rcases hs j l with h | ⟨x, _, h⟩
    · exact ⟨0, by rw [h]; exact Set.empty_subset _⟩
    · exact ⟨x, h⟩
  choose base hbase using hs'
  obtain ⟨𝒜2, τ2, hR2, hb⟩ := (@Fact.out ExistsFineRefinement _) 𝒜1 (fun i => (𝒜1.chart i).source)
    (fun i => (𝒜1.chart i).open_source) (fun p => 𝒜1.exists_mem_chart_source p)
  refine ⟨𝒜2, τ ∘ τ2, fun j l => liftingChartIndex N Oo (τ (τ2 j)) (τ (τ2 l)) (base (τ2 j) (τ2 l)),
    ⟨refines_trans hR hR2, fun j l y hy => ?_⟩, fun j => ?_⟩
  · exact (hbase _ _ (refines_overlap_subset hR2 j l hy)).2
  · obtain ⟨x, ρ, _, h⟩ := (hb j).2.2
    rw [h]; exact convex_ball x ρ

end SpinCocycleLift
end MonopoleEquations
