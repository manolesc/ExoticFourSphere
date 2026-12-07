import MonopoleEquations.QuotientGluingModel.NeighborCompatibilityPairs
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeighborTubeCompatibility
open MonopoleEquations.BubbleGluing

variable {g : GluingData}
lemma isNeighborCompatible_of_normalizedTubeChart_eq (E : StandingAssumptions g) : ∀ D D', D ≠ D' → ∀ p ∈ g.normalizedTubeDomain D, ∀ p' ∈ g.normalizedTubeDomain D',
    g.normalizedTubeChart D p = g.normalizedTubeChart D' p' → IsNeighborCompatible g D D' p p' := by
  intro D D' hne p hp p' hp' he
  have hc := (E.tube_atlas.tubeOverlapsAtCorners D D' hne _ hp.2.2 _ hp'.2.2).mp he
  cases D <;> cases D' <;> simp only [IsCornerGluing, or_false, false_or] at hc
  · exact E.isNeighborCompatible_vertical_verticalDeck hp hp' he hc
  · exact E.isNeighborCompatible_vertical_horizontalDeck hp hp' he hc
  · exact E.isNeighborCompatible_vertical_horizontalNegDeck hp hp' he hc
  · exact E.isNeighborCompatible_verticalDeck_vertical hp hp' he hc
  · exact E.isNeighborCompatible_verticalDeck_horizontal hp hp' he hc
  · exact E.isNeighborCompatible_verticalDeck_horizontalNeg hp hp' he hc
  · exact E.isNeighborCompatible_verticalInv_verticalInvDeck hp hp' he hc
  · exact E.isNeighborCompatible_verticalInv_horizontal hp hp' he hc
  · exact E.isNeighborCompatible_verticalInv_horizontalNegDeck hp hp' he hc
  · exact E.isNeighborCompatible_verticalInvDeck_verticalInv hp hp' he hc
  · exact E.isNeighborCompatible_verticalInvDeck_horizontalDeck hp hp' he hc
  · exact E.isNeighborCompatible_verticalInvDeck_horizontalNeg hp hp' he hc
  · exact E.isNeighborCompatible_horizontal_verticalDeck hp hp' he hc
  · exact E.isNeighborCompatible_horizontal_verticalInv hp hp' he hc
  · exact E.isNeighborCompatible_horizontal_horizontalDeck hp hp' he hc
  · exact E.isNeighborCompatible_horizontalDeck_vertical hp hp' he hc
  · exact E.isNeighborCompatible_horizontalDeck_verticalInvDeck hp hp' he hc
  · exact E.isNeighborCompatible_horizontalDeck_horizontal hp hp' he hc
  · exact E.isNeighborCompatible_horizontalNeg_verticalDeck hp hp' he hc
  · exact E.isNeighborCompatible_horizontalNeg_verticalInvDeck hp hp' he hc
  · exact E.isNeighborCompatible_horizontalNeg_horizontalNegDeck hp hp' he hc
  · exact E.isNeighborCompatible_horizontalNegDeck_vertical hp hp' he hc
  · exact E.isNeighborCompatible_horizontalNegDeck_verticalInv hp hp' he hc
  · exact E.isNeighborCompatible_horizontalNegDeck_horizontalNeg hp hp' he hc
end MonopoleEquations.NeighborTubeCompatibility
