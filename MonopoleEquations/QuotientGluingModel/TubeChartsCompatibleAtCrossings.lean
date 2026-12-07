import MonopoleEquations.QuotientGluingModel.HorizontalDeckChartGluing
open scoped ComplexConjugate
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

theorem tubeChartsCompatibleAtCrossings_holds [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact NeighborPropertiesHold] [Fact MiddleDomainPropertiesHold] : TubeChartsCompatibleAtCrossings := by
  intro g hO
  have hA : g.CutoffProfileProperties := (Fact.out : ParameterBoundsHold) g hO
  have hN : g.FromNormalizedProperties := (Fact.out : NormalizationPropertiesHold) g hO
  have hB : g.TubeNeighborProperties := (Fact.out : NeighborPropertiesHold) g hO
  have hM : g.MiddleDomainProperties := (Fact.out : MiddleDomainPropertiesHold) g hO
  exact ⟨MonopoleEquations.TubeChartGluing.exists_verticalInv_chart_horizontalGluingMap_of_verticalDeck g hO hA hN hB hM, MonopoleEquations.TubeChartGluing.exists_horizontalNeg_chart_horizontalGluingMap_of_horizontalDeck g hO hA hN hB hM,
    MonopoleEquations.TubeChartGluing.normalizedTubeChart_verticalGluingMap_eq_horizontalDeckPeriodMap g hO hA hN hB hM⟩

instance instFactTubeChartsCompatibleAtCrossings [Fact ParameterBoundsHold] [Fact NormalizationPropertiesHold] [Fact NeighborPropertiesHold]
    [Fact MiddleDomainPropertiesHold] : Fact TubeChartsCompatibleAtCrossings := ⟨tubeChartsCompatibleAtCrossings_holds⟩

end MonopoleEquations.BubbleGluing
