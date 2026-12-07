import MonopoleEquations.QuotientGluingModel.VerticalFoldedPairs
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

theorem midVerticalPairs_holds [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] [Fact ParameterBoundsHold] [Fact NeighborPropertiesHold] [Fact TubeStripPropertiesHold]
    [Fact FourManifoldQuotient.BasicCutoffProperties] : MidVerticalPairs := by
  intro g hg C X _ _ _ M
  have hP : g.CutoffProfileProperties := (Fact.out : ParameterBoundsHold) g hg
  have hS : g.NormalizedTubeChartProperties := (Fact.out : TubeStripPropertiesHold) g hg
  have hN : g.TubeNeighborProperties := (Fact.out : NeighborPropertiesHold) g hg
  have hb : FourManifoldQuotient.BasicCutoffProperties := Fact.out
  refine ⟨Real.exp_pos _, by linarith [MonopoleEquations.VerticalMidRegion.exp_neg_depth_div_two_le g hP], ?_, ?_, ?_⟩
  · exact fun u hu ϑ => MonopoleEquations.VerticalMidRegion.verticalGluedPair_tubeAtInfinitySub_tubeNearZeroOne g hg hP hS hN hb C M u hu ϑ
  · exact fun w hw ϑ => MonopoleEquations.VerticalMidRegion.verticalDeckFoldedPair_tubeNearZeroNegOne g hg hP hS hN hb C M w hw ϑ
  · exact fun w hw ϑ => MonopoleEquations.VerticalMidRegion.verticalInvFoldedPair_tubeAtInfinityAdd g hg hP hS hN hb C M w hw ϑ

instance instFactMiddleRegionInstantonEstimate
    [Fact TubeCoordMembership] [Fact OffFixedPieceCharacterization] [Fact ParameterBoundsHold] [Fact NeighborPropertiesHold] [Fact TubeStripPropertiesHold] [Fact FourManifoldQuotient.BasicCutoffProperties] :
    Fact MidVerticalPairs := ⟨midVerticalPairs_holds⟩

end MonopoleEquations.BubbleGluing
