import MonopoleEquations.RadialAndCylinderGauges.GaugeActionLinearization
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations GaugeActionFormulas

theorem gaugeActionCoordFormulas_of_properties [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] [Fact FieldEquationsCoordFormulas] : GaugeActionCoordFormulas := by
  intro m U hm g hg c hc
  refine ⟨contDiffOn_gaugeAction hm hg hc, fun h hh z hz => gaugeAction_mul hm hg hh c hz, fun z _ => gaugeAction_one m c z,
    fun z hz => ?_⟩
  have hgd := differentiableAt_of_contDiffOn hm.isOpen hg.contDiffOn hz
  refine ⟨potentialRe_gaugeAction hm c hz hgd, potentialIm_gaugeAction hm c hz hgd, firstFiberPotential_gaugeAction hm c hz hgd, secondFiberPotential_gaugeAction hm c hz hgd, rfl,
    curvatureReIm_gaugeAction hm hg hc hz, (toGaugeAlgebra_ofGaugeAlgebra_deriv_mul_star hm hg hz).1, (toGaugeAlgebra_ofGaugeAlgebra_deriv_mul_star hm hg hz).2, fun t => fieldEquations_gaugeAction hm hg hc t hz,
    fun t₀ t' => defectDensity_gaugeAction hm hg hc hz t₀ t', fun t => sumOfSquaresCurrent_gaugeAction hm hg hc hz t,
    fun e t he => perturbedEquations_gaugeAction hm hg hc hz e t he, fun v hv t e he => ⟨perturbedLinearization_gaugeAction hm hg hc hv t e hz he,
    gaugeFixingCondition_gaugeAction hm hg c hv t hz⟩⟩

instance instFactGaugeActionCoordFormulas [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] [Fact FieldEquationsCoordFormulas] :
    Fact GaugeActionCoordFormulas := ⟨gaugeActionCoordFormulas_of_properties⟩

end MonopoleEquations
