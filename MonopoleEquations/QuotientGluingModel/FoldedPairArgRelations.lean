import MonopoleEquations.QuotientGluingModel.FoldedGluedPairCancellation
import MonopoleEquations.QuotientGluingModel.HorizontalPairOffsetSum
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

theorem foldedPairArgRelations_holds [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] [Fact ClosedPieceMapCompatible] [Fact NeighborPropertiesHold] [Fact NormalizationPropertiesHold] [Fact MiddleDomainPropertiesHold]
    [Fact TubeChartsCompatibleAtCrossings] [Fact BasicCutoffProperties] [Fact ParameterBoundsHold] : FoldedPairArgRelations := by
  intro g hg C X _ _ _ M
  exact ⟨RealBasePointBounds.exists_horizontal_pairs_offset_sum_eq_zero Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out
      Fact.out hg M,
    RealBasePointBounds.exists_foldedPair_foldedPair_gluedPair_cancel Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out Fact.out
      Fact.out hg M⟩

instance instFactFixedPieceCoordMatch
    [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] [Fact ClosedPieceMapCompatible] [Fact NeighborPropertiesHold] [Fact NormalizationPropertiesHold] [Fact MiddleDomainPropertiesHold]
    [Fact TubeChartsCompatibleAtCrossings] [Fact BasicCutoffProperties] [Fact ParameterBoundsHold] : Fact FoldedPairArgRelations := ⟨foldedPairArgRelations_holds⟩

end MonopoleEquations.BubbleGluing
