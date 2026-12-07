import MonopoleEquations.QuotientGluingModel.HorizontalDeckOffFixedPiece
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

theorem offFixedPieceCharacterization_holds [Fact ClosedPieceMapCompatible] [Fact EtalePreservedByFolding] [Fact TopologicalPropertiesHold] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding]
    [Fact FoldGluingRespectsRelAfterWalls] [Fact MiddleDomainPropertiesHold] [Fact FoldingMapsAreInvolutions] [Fact TubeStripPropertiesHold] [Fact HorizontalDeckFoldRelProperties] [Fact TubeChartsCompatibleAtCrossings] : OffFixedPieceCharacterization := by
  intro g hg C X _ _ _ M
  exact ⟨fun u hu h13 h23 => InvolutionFixedPoints.mem_offFixedPiece_of_truncLogRadius_pos hg M hu h13 h23,
    fun u hu hPc => InvolutionFixedPoints.mem_offFixedPiece_of_notMem_middlePieceAwayFromCorners hg M hu hPc,
    fun p hp hp1 hPc => InvolutionFixedPoints.mem_offFixedPiece_iff_norm_ne_one hg M hp hp1 hPc,
    fun N s θ hN h1 hPc => InvolutionFixedPoints.mem_offFixedPiece_horizontalDeck_iff hg M N s θ hN h1 hPc⟩

instance instFactOffFixedPieceCharacterization
    [Fact ClosedPieceMapCompatible] [Fact EtalePreservedByFolding] [Fact TopologicalPropertiesHold] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding]
    [Fact FoldGluingRespectsRelAfterWalls] [Fact MiddleDomainPropertiesHold] [Fact FoldingMapsAreInvolutions] [Fact TubeStripPropertiesHold] [Fact HorizontalDeckFoldRelProperties] [Fact TubeChartsCompatibleAtCrossings] :
    Fact OffFixedPieceCharacterization := ⟨offFixedPieceCharacterization_holds⟩

end MonopoleEquations.BubbleGluing
