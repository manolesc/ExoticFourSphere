import MonopoleEquations.BubbleTreeModels.InvariantProbabilityMeasures
import MonopoleEquations.BubbleTreeModels.NestedSmoothCutoffs
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SmoothCutoffsAndInvariantMeasures

theorem nonempty_chartCutoffs (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
    (𝒜 : FiniteAtlas X) : Nonempty (ChartCutoffs 𝒜) := by
  classical
  obtain ⟨v, hvU, hvc, hvs⟩ := exists_iUnion_eq_closed_subset (u := fun a => (𝒜.chart a).source)
    (fun a => (𝒜.chart a).open_source) (fun _ => Set.toFinite _)
    (by
      ext p
      simp only [mem_iUnion, mem_univ, iff_true]
      exact 𝒜.exists_mem_chart_source p)
  let T : Fin 𝒜.numCharts → Set RealFourSpace := fun a => {x | ∃ h : (𝒜.chartTarget a).Nonempty, x = h.some}
  let K : Fin 𝒜.numCharts → Set RealFourSpace := fun a => 𝒜.chart a '' v a ∪ T a
  have hT : ∀ a, (T a).Subsingleton := by
    rintro a x ⟨h, rfl⟩ y ⟨h', rfl⟩
    rfl
  have hK : ∀ a, IsCompact (K a) := fun a =>
    ((hvc a).isCompact.image_of_continuousOn ((𝒜.chart a).continuousOn.mono (hvs a))).union
      (hT a).finite.isCompact
  have hKU : ∀ a, K a ⊆ 𝒜.chartTarget a := by
    intro a x hx
    rcases hx with ⟨p, hp, rfl⟩ | ⟨h, rfl⟩
    · exact (𝒜.chart a).map_source (hvs a hp)
    · exact h.some_mem
  choose ρ rt hρ hrt hcs hsupp hb hone hK1 using
    fun a => exists_nested_contDiff_cutoffs (hK a) (𝒜.chart a).open_target (hKU a)
  refine ⟨⟨ρ, rt, fun a => ⟨hρ a, hrt a⟩, fun a => ⟨hcs a, hsupp a⟩, hb, hone, ?_, ?_⟩⟩
  · rintro a ⟨x, hx⟩
    have h : (𝒜.chartTarget a).Nonempty := ⟨x, hx⟩
    exact ⟨h.some, by rw [hK1 a _ (Or.inr ⟨h, rfl⟩)]; norm_num⟩
  · intro q
    have hq : q ∈ ⋃ a, v a := by rw [hvU]; trivial
    obtain ⟨a, ha⟩ := mem_iUnion.mp hq
    exact ⟨a, hvs a ha, by rw [hK1 a _ (Or.inl ⟨q, ha, rfl⟩)]; norm_num⟩

end SmoothCutoffsAndInvariantMeasures

theorem exists_invariantProbabilityMeasures_and_chartCutoffs [Fact FactorwiseNormalizeIsSmoothRetraction] : ExistsInvariantMeasuresAndCutoffs :=
  ⟨fun r s => ⟨⟨SmoothCutoffsAndInvariantMeasures.invariantProbabilityMeasures r s⟩, SmoothCutoffsAndInvariantMeasures.compactSpace_gaugeGroup r s, SmoothCutoffsAndInvariantMeasures.secondCountableTopology_gaugeGroup r s⟩,
    fun X _ _ _ _ 𝒜 => SmoothCutoffsAndInvariantMeasures.nonempty_chartCutoffs X 𝒜⟩

instance instFactExistsInvariantMeasuresAndCutoffs [Fact FactorwiseNormalizeIsSmoothRetraction] : Fact ExistsInvariantMeasuresAndCutoffs := ⟨exists_invariantProbabilityMeasures_and_chartCutoffs⟩

end MonopoleEquations
