import MonopoleEquations.CuspNeckDensities.UniformChartPullback
import MonopoleEquations.CuspNeckDensities.RescaledJetBoundsOfPositiveTrace
open scoped ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.UniformChartOperations

theorem hasUniformChartSpec_of_carries [Fact CarriesHolomorphicallySpec] : HasUniformChartSpec where
  mono := fun h hC hC_le hm hW hS hD => hasUniformChart_mono h hC hC_le hm hW hS hD
  restrict_sublevel := fun hA hbe h => hasUniformChart_restrict_cuspDepth_le hA hbe h
  translate_latticePoint := fun l j k hσ h hS => hasUniformChart_add_latticePoint (Fact.out : CarriesHolomorphicallySpec) l j k hσ h hS
  exists_const_comp_reparam := fun C K hC => exists_hasUniformChart_comp_reparam C K hC
  pullback := fun hσ hN hN' h1 h2 hl h => hasUniformChart_pullback (Fact.out : CarriesHolomorphicallySpec) hσ hN hN' h1 h2 hl h

instance instFactHasUniformChartSpec [Fact CarriesHolomorphicallySpec] : Fact HasUniformChartSpec := ⟨hasUniformChartSpec_of_carries⟩

theorem uniformRescaledDiscBounds_of_traceSecondDerivRules [Fact TraceSecondDerivRules] : UniformRescaledDiscBounds := by
  intro E F _ _ _ _ _ O K f u b r₀ ε hO hK hKO hf hu hb hlap hr₀ hε
  exact exists_rescaled_jetBoundedOn_of_traceSecondDeriv_pos (Fact.out : TraceSecondDerivRules) O K f u b r₀ ε hO hK hKO hf hu hb hlap hr₀ hε

instance instFactUniformRescaledDiscBounds [Fact TraceSecondDerivRules] : Fact UniformRescaledDiscBounds := ⟨uniformRescaledDiscBounds_of_traceSecondDerivRules⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
