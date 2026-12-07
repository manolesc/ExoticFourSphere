import MonopoleEquations.ThinTubeGluing.DeformationOperatorSymbolSmoothness
import MonopoleEquations.ThinTubeGluing.GaugeActionProperties
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions DeformationOperatorStructure

theorem deformationOperatorCalculus_of_properties [Fact InfinitesimalGaugeActionProperties] [Fact GaugeTransformProperties] [Fact EquationExpansionProperties] : DeformationOperatorCalculus := by
  refine ⟨satisfiesAnticommutationRelations_deformationSymbol, fun e U N c he hN hc hq => ?_⟩
  obtain ⟨hE1, hE2, hE3⟩ := (Fact.out : EquationExpansionProperties) e U N c he hN hc hq
  refine ⟨exists_deformationOperator_eq_symbolFrameOperator he hN hc, hE1, hE2, fun v hv => ?_, (Fact.out : InfinitesimalGaugeActionProperties) e U N c he hN hc hq,
    (Fact.out : GaugeTransformProperties) e U N c he hN hc hq⟩
  obtain ⟨t1, t2, t3⟩ := contDiffOn_deformationOperator_and_components he hN hc hv
  refine ⟨t1, t2, t3, fun x hx => ?_⟩
  obtain ⟨n1, n2, n3⟩ := hE3 v hv x hx
  exact ⟨n1, n2, n3, fun χ w hχ hw => deformationOperator_smul_add_apply he hN hc hv hx χ w hχ hw⟩

instance instFactDeformationOperatorCalculus [Fact InfinitesimalGaugeActionProperties] [Fact GaugeTransformProperties] [Fact EquationExpansionProperties] :
    Fact DeformationOperatorCalculus := ⟨deformationOperatorCalculus_of_properties⟩

end MonopoleEquations
