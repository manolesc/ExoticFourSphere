import MonopoleEquations.QuotientGluingModel.GluingRelationOfCoverCoords
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.ScaledLogNormIdentities

theorem coverCoordsPropertiesHold [Fact ParameterBoundsHold] [Fact MiddleDomainPropertiesHold] [Fact NeighborPropertiesHold] [Fact GluingMapsAreStripGluingMaps] [Fact TubeChartsCompatibleAtCrossings] : CoverCoordsPropertiesHold := by
  intro g hg
  have hP : g.CutoffProfileProperties := (Fact.out : ParameterBoundsHold) g hg
  have hM : g.MiddleDomainProperties := (Fact.out : MiddleDomainPropertiesHold) g hg
  have hN : g.TubeNeighborProperties := (Fact.out : NeighborPropertiesHold) g hg
  have hW := ((Fact.out : GluingMapsAreStripGluingMaps) g hg)
  have hJ : TubeChartsCompatibleAtCrossings := Fact.out
  exact ⟨fun y a h => mem_middleDomain_of_hasCoverCoords g hM h, fun y h1 h2 hZ => exists_hasCoverCoords g hP h1 h2 hZ,
    fun y a j k h => hasCoverCoords_add_torusLattice g j k h, fun y a a' h h' => relAfterWalls_of_hasCoverCoords g hP hM hN hW hJ hg h h',
    fun b => exists_hasCoverCoords_of_mem_tubeStrip g hP b⟩

instance instFactModelMapPropertiesHold [Fact ParameterBoundsHold] [Fact MiddleDomainPropertiesHold] [Fact NeighborPropertiesHold]
    [Fact GluingMapsAreStripGluingMaps] [Fact TubeChartsCompatibleAtCrossings] : Fact CoverCoordsPropertiesHold := ⟨coverCoordsPropertiesHold⟩

end MonopoleEquations.BubbleGluing
