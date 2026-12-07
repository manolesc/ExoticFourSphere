import MonopoleEquations.QuotientGluingModel.HorizontalTubeReflectionCoords
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

theorem coverCoordsLocallySmooth [Fact TubeStripPropertiesHold] [Fact MiddleDomainPropertiesHold] : CoverCoordsLocallySmooth := fun g hg y a h =>
  HorizontalTubeLocalCharts.exists_localDiffeo_hasCoverCoords ((Fact.out : TubeStripPropertiesHold) g hg) ((Fact.out : MiddleDomainPropertiesHold) g hg) y a h

instance instFactModelMapLocal [Fact TubeStripPropertiesHold] [Fact MiddleDomainPropertiesHold] : Fact CoverCoordsLocallySmooth := ⟨coverCoordsLocallySmooth⟩

theorem labelSwapIsFold [Fact MiddleDomainPropertiesHold] [Fact HorizontalDeckFoldRelProperties] [Fact FoldingMapsAreInvolutions] [Fact ParameterBoundsHold] : LabelSwapIsFold := by
  intro g hg y a h
  have hM := (Fact.out : MiddleDomainPropertiesHold) g hg
  have hL : 0 < g.depth := by have := ((Fact.out : ParameterBoundsHold) g hg).depth_ge; linarith
  refine ⟨HorizontalTubeLocalCharts.exists_isReflection hL y.2, fun z' hz => ?_⟩
  rcases h with ⟨ha1, p, hp, j, ha2, hp2, hy1⟩ | ⟨ha1, p, hp, j, k, ha2, hn, hp2, hy1⟩
  · exact HorizontalTubeLocalCharts.exists_hasCoverCoords_reflection_of_horizontalDeck hM ((Fact.out : HorizontalDeckFoldRelProperties) g hg).2.1 y a ha1 p hp j ha2 hp2 hy1 z' hz
  · exact HorizontalTubeLocalCharts.exists_hasCoverCoords_reflection_of_horizontalNeg hM ((Fact.out : FoldingMapsAreInvolutions) g hg).2.2.1 y a ha1 p hp j k ha2 hn hp2 hy1 z' hz

instance instFactModelMapFoldCompatible [Fact MiddleDomainPropertiesHold] [Fact HorizontalDeckFoldRelProperties] [Fact FoldingMapsAreInvolutions] [Fact ParameterBoundsHold] :
    Fact LabelSwapIsFold := ⟨labelSwapIsFold⟩

end MonopoleEquations.BubbleGluing
