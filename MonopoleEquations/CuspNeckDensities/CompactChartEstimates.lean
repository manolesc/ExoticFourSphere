import MonopoleEquations.CuspNeckDensities.CompactRegionCharts

noncomputable section
namespace MonopoleEquations
open MonopoleEquations.SurfaceDegenerationHypotheses

theorem compactConditionHolds [Fact SmoothDiffeoFamilyClosure] [Fact PunctureEstimatesHold] [Fact TraceSecondDerivRules] [Fact CarriesHolomorphicallySpec] : CompactConditionHolds :=
  fun P hS => CompactRegionDiscCharts.hasCompactCharts P hS (@Fact.out SmoothDiffeoFamilyClosure _) (@Fact.out PunctureEstimatesHold _) (@Fact.out TraceSecondDerivRules _)
    (@Fact.out CarriesHolomorphicallySpec _)

instance instFactCompactChartEstimates
    [Fact SmoothDiffeoFamilyClosure] [Fact PunctureEstimatesHold] [Fact TraceSecondDerivRules] [Fact CarriesHolomorphicallySpec] : Fact CompactConditionHolds :=
  ⟨compactConditionHolds⟩

end MonopoleEquations
