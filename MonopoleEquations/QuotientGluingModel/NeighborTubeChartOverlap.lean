import MonopoleEquations.QuotientGluingModel.TubeChartTransitions
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeighborTubeCompatibility
open MonopoleEquations.BubbleGluing

variable {g : GluingData}
lemma exists_tubeChart_neighbor_eq_of_neighborOffset_lt (E : StandingAssumptions g) : ∀ D j, ∀ p ∈ g.normalizedTubeDomain D, g.neighborOffset D j p.2 < 100 →
    ∃ p' ∈ g.normalizedTubeDomain (neighbor D j), g.normalizedTubeChart (neighbor D j) p' = g.normalizedTubeChart D p := by
  intro D j p hp h
  cases D <;> fin_cases j
  · exact E.exists_tubeChart_horizontalNegDeck_eq_vertical hp h
  · exact E.exists_tubeChart_horizontalDeck_eq_vertical hp h
  · exact E.exists_tubeChart_verticalDeck_eq_vertical hp h
  · exact E.exists_tubeChart_horizontalNeg_eq_verticalDeck hp h
  · exact E.exists_tubeChart_horizontal_eq_verticalDeck hp h
  · exact E.exists_tubeChart_vertical_eq_verticalDeck hp h
  · exact E.exists_tubeChart_horizontal_eq_verticalInv hp h
  · exact E.exists_tubeChart_horizontalNegDeck_eq_verticalInv hp h
  · exact E.exists_tubeChart_verticalInvDeck_eq_verticalInv hp h
  · exact E.exists_tubeChart_horizontalDeck_eq_verticalInvDeck hp h
  · exact E.exists_tubeChart_horizontalNeg_eq_verticalInvDeck hp h
  · exact E.exists_tubeChart_verticalInv_eq_verticalInvDeck hp h
  · exact E.exists_verticalDeck_eq_horizontal_of_scaledLogNorm_lt hp h
  · exact E.exists_tubeChart_verticalInv_eq_horizontal hp h
  · exact E.exists_tubeChart_horizontalDeck_eq_horizontal hp h
  · exact E.exists_vertical_eq_horizontalDeck_of_scaledLogNorm_lt hp h
  · exact E.exists_tubeChart_verticalInvDeck_eq_horizontalDeck hp h
  · exact E.exists_tubeChart_horizontal_eq_horizontalDeck hp h
  · exact E.exists_verticalInvDeck_eq_horizontalNeg_of_scaledLogNorm_lt hp h
  · exact E.exists_tubeChart_verticalDeck_eq_horizontalNeg hp h
  · exact E.exists_tubeChart_horizontalNegDeck_eq_horizontalNeg hp h
  · exact E.exists_verticalInv_eq_horizontalNegDeck_of_scaledLogNorm_lt hp h
  · exact E.exists_tubeChart_vertical_eq_horizontalNegDeck hp h
  · exact E.exists_tubeChart_horizontalNeg_eq_horizontalNegDeck hp h

end MonopoleEquations.NeighborTubeCompatibility
