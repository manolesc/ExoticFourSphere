import MonopoleEquations.WeightedAnalysis.FibreAlgebraLimitCentralizer

noncomputable section

namespace MonopoleEquations

open PlanarFieldEquations ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem holonomyCentraliserProperties [Fact FieldComponentProperties] : HolonomyCentraliserProperties := by
  intro D hD s
  exact ⟨HolonomyCentralizer.mem_gaugeAlgebraLimitSubspace_iff_adjointAction_eq D hD s, fun w hw => HolonomyCentralizer.norm_le_norm_adjointAction_sub_of_orthogonal_fixed D hD s w hw,
    fun g hg hc => HolonomyCentralizer.gaugeToFibreAlgebra_mem_fibreAlgebraLimitSubspace_of_commute D hD s g hg hc, fun ξ hξ a => HolonomyCentralizer.couplingScale_mem_gaugeAlgebraLimitSubspace D ξ hξ a,
    fun ξ hξ θ => HolonomyCentralizer.adjointAction_torusExp_exponentsAt_eq_start D ξ hξ s θ, fun w hw θ => HolonomyCentralizer.fibreConj_torusExp_exponentsAt_eq_start D s w hw θ⟩

instance instFactCentreProperties [Fact FieldComponentProperties] : Fact HolonomyCentraliserProperties := ⟨holonomyCentraliserProperties⟩

end MonopoleEquations
