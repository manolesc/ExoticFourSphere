import MonopoleEquations.WeightedAnalysis.TorusPathConjugationLimits
open scoped Topology ContDiff
noncomputable section
namespace MonopoleEquations
open TorusPathConjugation

theorem tipParallelSectionProperties_holds [Fact FieldComponentProperties] [Fact FrameChangeActionProperties] [Fact HolonomyCentraliserProperties] [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] :
    TipParallelSectionProperties := by
  intro D hD
  exact ⟨fibreOne_mem_fibreAlgebraLimitSubspace D, fun w hw => ⟨star_mem_fibreAlgebraLimitSubspace D hw, ofGaugeAlgebra_gaugePart_mem_gaugeAlgebraLimitSubspace D hw, fun w' hw' => mul_mem_fibreAlgebraLimitSubspace D hw hw', fun ξ hξ => adjointPart_apply_mem_gaugeAlgebraLimitSubspace D hw hξ,
    isScaledDerivBounded_fibreAlgebraAngularTransport D hw, fun z hz => ⟨fibreAlgebraAngularTransport_eq_negationSymmetry D hw hz, fderiv_fibreAlgebraAngularTransport_self_eq_zero D hw hz, fun r θ hr => fibreAlgebraAngularTransport_polar_eq_fibreConj D hw r θ hr,
    fun s => fderiv_fibreAlgebraAngularTransport_I_mul_eq_commutator D hD hw hz s⟩⟩,
    fun ξ hξ => ⟨infinitesimalToFibreAlgebra_mem_fibreAlgebraLimitSubspace D hξ, isScaledDerivBounded_gaugeAlgebraAngularTransport D hξ, fun z hz => ⟨gaugeAlgebraAngularTransport_eq_negationSymmetry D hξ hz, fderiv_gaugeAlgebraAngularTransport_self_eq_zero D hξ hz,
      fun r θ hr => gaugeAlgebraAngularTransport_polar_eq_adjointAction D hξ r θ hr, fun s => fderiv_gaugeAlgebraAngularTransport_I_mul_eq_bracket D hD hξ hz s⟩⟩,
    fun w w' ξ z => ⟨fibreAlgebraAngularTransport_mul D w w' z, fibreAlgebraAngularTransport_star D w z, fibreAlgebraAngularTransport_fibreOne D z, fibreAlgebraAngularTransport_infinitesimalToFibreAlgebra D ξ z, gaugeAlgebraAngularTransport_ofGaugeAlgebra_gaugePart D w z,
      gaugeAlgebraAngularTransport_adjointPart D w ξ z, norm_gaugeAlgebraAngularTransport D ξ z⟩, exists_norm_fibreAlgebraAngularTransport_le_and_le D,
    fun g => ⟨fibreAlgebraFunction_isScaledDerivBounded D g, fun z hz => fibreAlgebraFunction_eq_fibreNegationSymmetry_neg D g hz, eq_zero_of_fibreAlgebraFunction_eq_zero D g, tendsto_fibreAlgebraFunction_nhdsWithin_zero D g, tendsto_fibreAlgebraFunction_cocompact D g⟩,
    fun ξ => ⟨gaugeAlgebraFunction_isScaledDerivBounded D ξ, fun z hz => gaugeAlgebraFunction_eq_gaugeNegationSymmetry_neg D ξ hz, eq_zero_of_gaugeAlgebraFunction_eq_zero D ξ, tendsto_gaugeAlgebraFunction_cocompact D ξ⟩,
    fun g h c z => fibreAlgebraFunction_add_and_smul D g h c z, fun g h c z => gaugeAlgebraFunction_add_and_smul D g h c z⟩

instance instFactTipParallelSectionProperties
    [Fact FieldComponentProperties] [Fact FrameChangeActionProperties] [Fact HolonomyCentraliserProperties] [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] :
    Fact TipParallelSectionProperties :=
  ⟨tipParallelSectionProperties_holds⟩

end MonopoleEquations
