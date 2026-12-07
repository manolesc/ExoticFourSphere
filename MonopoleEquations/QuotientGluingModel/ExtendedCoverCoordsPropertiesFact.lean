import MonopoleEquations.QuotientGluingModel.ExtendedCoverLocalCoords
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.ExtendedCoverCharts

theorem extendedCoverCoordsPropertiesHold_of_facts [Fact MemMiddleDomainIffTubeCoords] [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold]
    [Fact TopologicalPropertiesHold] [Fact GluingMapsAreStripGluingMaps] [Fact TubeChartsCompatibleAtCrossings] : ExtendedCoverCoordsPropertiesHold := by
  intro g hg
  have hX : MemMiddleDomainIffTubeCoords := Fact.out
  have hP : g.CutoffProfileProperties := (Fact.out : ParameterBoundsHold) g hg
  have hNr : g.FromNormalizedProperties := (Fact.out : NormalizationPropertiesHold) g hg
  have hS : g.NormalizedTubeChartProperties := (Fact.out : TubeStripPropertiesHold) g hg
  have hN : g.TubeNeighborProperties := (Fact.out : NeighborPropertiesHold) g hg
  have hM : g.MiddleDomainProperties := (Fact.out : MiddleDomainPropertiesHold) g hg
  have hT : g.TopologicalProperties := (Fact.out : TopologicalPropertiesHold) g hg
  have hW := (Fact.out : GluingMapsAreStripGluingMaps) g hg
  have hJ : TubeChartsCompatibleAtCrossings := Fact.out
  exact ⟨fun y a h => hasExtendedCoverCoords_of_hasCoverCoords g hM h, fun y a h hl => hasCoverCoords_of_hasExtendedCoverCoords g hM h hl, fun y a h => fst_ne_zero_and_neg_one_lt_of_hasExtendedCoverCoords g hX hg hNr h,
    fun y a j k h => hasExtendedCoverCoords_add_torusLattice g j k h, fun y a a' h h' => relAfterWalls_of_hasExtendedCoverCoords g hX hP hM hN hNr hW hJ hg h h',
    exists_hasExtendedCoverCoords_of_mem_middleDomain g hX hg hP, fun y h1 h2 hZ H23 H13 => mem_extendedCoverDomain_of_relativeNormalSize_lt g hX hg hP hNr h1 h2 hZ H23 H13,
    fun y a h => exists_local_extendedCoverCoords hS hT y a h⟩

instance instFactExtendedCoverCoordsPropertiesHold
    [Fact MemMiddleDomainIffTubeCoords] [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact TubeStripPropertiesHold] [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold] [Fact TopologicalPropertiesHold]
    [Fact GluingMapsAreStripGluingMaps] [Fact TubeChartsCompatibleAtCrossings] : Fact ExtendedCoverCoordsPropertiesHold := ⟨extendedCoverCoordsPropertiesHold_of_facts⟩

end MonopoleEquations.BubbleGluing
