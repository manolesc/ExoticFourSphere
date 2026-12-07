import MonopoleEquations.ChartVolumeGradientBounds.BubbleGluingConditions

namespace MonopoleEquations.BubbleGluing

theorem chartExistenceAndWeightBoundHold_of_parts [Fact ExistsQuasiChartBelowCapRadius] [Fact WeightTimesMultiplicityLeOne] : ChartExistenceAndWeightBoundHold := by
  have h := HoldsForAdmissibleData.and_const (Fact.out : ExistsQuasiChartBelowCapRadius) (Fact.out : WeightTimesMultiplicityLeOne)
  refine HoldsForAdmissibleData.mono h ?_
  intro a _ _ _ _ hp s hs x hx
  exact ⟨hp.1 s hs x hx, hp.2 s hs x hx⟩

instance instFactScaleSelectionHolds [Fact ExistsQuasiChartBelowCapRadius] [Fact WeightTimesMultiplicityLeOne] : Fact ChartExistenceAndWeightBoundHold :=
  ⟨chartExistenceAndWeightBoundHold_of_parts⟩

end MonopoleEquations.BubbleGluing
