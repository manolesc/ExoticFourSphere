import MonopoleEquations.QuotientGluingModel.ChartInjectivityEtaleHypotheses
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.ChartInjectivity

theorem chartInjectivityHypotheses_of_isAdmissible [Fact ParameterBoundsHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact TubeChartsCompatibleAtCrossings] [Fact GluingMapsAreStripGluingMaps]
    [Fact FoldingMapsAreInvolutions] [Fact HorizontalDeckFoldRelProperties] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding] (g : GluingData) (hg : g.IsAdmissible) : ChartInjectivityHypotheses g := by
  have hJ := (Fact.out : TubeChartsCompatibleAtCrossings) g hg
  have hW := (Fact.out : GluingMapsAreStripGluingMaps) g hg
  have hF := (Fact.out : FoldingMapsAreInvolutions) g hg
  exact ⟨(Fact.out : ParameterBoundsHold) g hg, (Fact.out : TubeStripPropertiesHold) g hg, (Fact.out : NeighborPropertiesHold) g hg,
    (Fact.out : MiddleDomainPropertiesHold) g hg, hJ.2.1, hJ.2.2, hW.1, hW.2, hF.2.2.1, ((Fact.out : HorizontalDeckFoldRelProperties) g hg).2.1,
    (Fact.out : PairGluingIsFolding) g hg, (Fact.out : FoldGluingIsFolding) g hg⟩

theorem coverCoordsInjectiveModLattice [Fact ParameterBoundsHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact TubeChartsCompatibleAtCrossings] [Fact GluingMapsAreStripGluingMaps]
    [Fact FoldingMapsAreInvolutions] [Fact HorizontalDeckFoldRelProperties] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding] : CoverCoordsInjectiveModLattice := by
  intro g hg y y' a a' h h' hR
  exact eq_add_torusLattice_of_relAfterSectors g (chartInjectivityHypotheses_of_isAdmissible g hg) h h' hR

instance instFactCoverCoordInjective
    [Fact ParameterBoundsHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact TubeChartsCompatibleAtCrossings] [Fact GluingMapsAreStripGluingMaps]
    [Fact FoldingMapsAreInvolutions] [Fact HorizontalDeckFoldRelProperties] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding] : Fact CoverCoordsInjectiveModLattice := ⟨coverCoordsInjectiveModLattice⟩

theorem swapFixedClassesOnFoldLocus [Fact ParameterBoundsHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact TubeChartsCompatibleAtCrossings] [Fact GluingMapsAreStripGluingMaps]
    [Fact FoldingMapsAreInvolutions] [Fact HorizontalDeckFoldRelProperties] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding] [Fact SectorGluingSymmIsFolding] [Fact CoverCoordsPropertiesHold] [Fact LabelSwapIsFold]
    [Fact EtalePreservedByFolding] [Fact TopologicalPropertiesHold] : SwapFixedClassesOnFoldLocus := by
  intro g hg a _ hR
  have hE := (Fact.out : EtalePreservedByFolding)
  have hT := (Fact.out : TopologicalPropertiesHold) g hg
  have E3 : IsEtaleEquivalence g.pieceDomain g.RelAfterSectors :=
    hE.2 _ _ _ _ _ (hE.2 _ _ _ _ _ (hE.2 _ _ _ _ _ (hE.1 _ _ hT.isOpen_pieceDomain) ((Fact.out : PairGluingIsFolding) g hg))
      ((Fact.out : FoldGluingIsFolding) g hg)) ((Fact.out : SectorGluingSymmIsFolding) g hg)
  exact exists_fixed_hasCoverCoords_of_relAfterSectors_swapLabel g ⟨chartInjectivityHypotheses_of_isAdmissible g hg, (Fact.out : CoverCoordsPropertiesHold) g hg, (Fact.out : LabelSwapIsFold) g hg, E3⟩ a hR

instance instFactCoverCoordFixedPoints
    [Fact ParameterBoundsHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact TubeChartsCompatibleAtCrossings] [Fact GluingMapsAreStripGluingMaps]
    [Fact FoldingMapsAreInvolutions] [Fact HorizontalDeckFoldRelProperties] [Fact PairGluingIsFolding] [Fact FoldGluingIsFolding] [Fact SectorGluingSymmIsFolding] [Fact CoverCoordsPropertiesHold] [Fact LabelSwapIsFold]
    [Fact EtalePreservedByFolding] [Fact TopologicalPropertiesHold] : Fact SwapFixedClassesOnFoldLocus := ⟨swapFixedClassesOnFoldLocus⟩

end MonopoleEquations.BubbleGluing
