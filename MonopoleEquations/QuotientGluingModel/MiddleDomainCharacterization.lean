import MonopoleEquations.QuotientGluingModel.MiddleDomainHorizontalNegBounds
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.MiddleDomainCharacterization
open MonopoleEquations.BubbleGluing

theorem normalizedTubeChart_mem_middleDomain_iff (g : GluingData) (hP : g.CutoffProfileProperties) (hR : g.FromNormalizedProperties) (hS : g.NormalizedTubeChartProperties) (hN : g.TubeNeighborProperties)
    (hK : TubeAtlas g.params) (D : TubeFace) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain D) :
    (g.normalizedTubeChart D p ∈ g.middleDomain ↔ -1 < g.scaledLogNorm p.1 ∧
      ∀ j, -1 < neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) ∧ 30 < ‖logCellCoords D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)‖) := by
  constructor
  · intro hu
    have h0 : -1 < g.scaledLogNorm p.1 := hu.2.1 D p hp rfl
    refine ⟨h0, fun j => ?_⟩
    by_cases hex : ∃ p' ∈ g.normalizedTubeDomain (neighbor D j), g.normalizedTubeChart (neighbor D j) p' = g.normalizedTubeChart D p
    · obtain ⟨p', hp', heq⟩ := hex
      exact neighborLogRadius_and_logCellCoords_gt_of_neighbor_eq g hN D j p hp hu p' hp' heq
    · have he : 100 ≤ g.neighborOffset D j p.2 := by
        by_contra hc; push Not at hc; exact hex (hN.exists_normalizedTubeChart_neighbor_eq D j p hp hc)
      have h24 : D = .horizontalNegDeck → j = 2 → g.scaledLogNorm p.1 < g.neighborOffset D j p.2 + 1 := by
        rintro rfl rfl
        have := scaledLogNorm_lt_of_mem_horizontalNegDeck g hP p hp
        by_contra hc; push Not at hc
        exact hex (exists_horizontalNeg_chart_eq_of_neighborOffset_lt g hP hR hK p hp (by linarith))
      exact neighborLogRadius_and_logCellCoords_gt_of_far D j _ _ h0 he h24
  · rintro ⟨h4, h6⟩
    exact normalizedTubeChart_mem_middleDomain_of_forall g hS hN D p hp h4 h6

end MonopoleEquations.MiddleDomainCharacterization

namespace MonopoleEquations.BubbleGluing

theorem memMiddleDomainIffTubeCoords [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] : MemMiddleDomainIffTubeCoords := fun g hg D p hp =>
  MonopoleEquations.MiddleDomainCharacterization.normalizedTubeChart_mem_middleDomain_iff g ((Fact.out : ParameterBoundsHold) g hg) ((Fact.out : NormalizationPropertiesHold) g hg) ((Fact.out : TubeStripPropertiesHold) g hg)
    ((Fact.out : NeighborPropertiesHold) g hg) hg.1 D p hp

instance instFactMemMiddleDomainIffTubeCoords [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold]
    [Fact NeighborPropertiesHold] : Fact MemMiddleDomainIffTubeCoords := ⟨memMiddleDomainIffTubeCoords⟩

end MonopoleEquations.BubbleGluing
