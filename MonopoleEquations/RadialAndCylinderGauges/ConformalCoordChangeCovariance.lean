import MonopoleEquations.RadialAndCylinderGauges.LinearizedEquationsPullback
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations FieldPullbackCovariance

theorem conformalCoordChangeCovariance [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] [Fact FrameChangeActionProperties] : ConformalCoordChangeCovariance := by
  intro U m U' m' ψ α hC h hh c hc
  have hW : WarpedFrameFormulas := Fact.out
  have hA : FrameChangeActionProperties := Fact.out
  have hL : InvariantUnderFiberTranslations := Fact.out
  exact ⟨contDiffOn_fieldPullback hC hA h hc, fun z hz => ⟨volumeDensity_eq_mul_norm_deriv_sq hC hz, scalarCurvature_eq_of_conformalCoordChange hC hW hz,
    fun t₀ t' => ⟨fieldEquations_fieldPullback hC hW hA hh hc hz _, defectDensity_fieldPullback hC hW hA hh hc hz t₀ t'⟩,
    fun g hg => gaugeAction_fieldPullback hC hW hA hL hh c hz g hg,
    fun v hv t₀ t' => ⟨linearizedEquations_fieldPullback hC hW hA hh hc hv _ hz, gaugeFixingCondition_fieldPullback_eq_adjointAction hC hW hA hh hc hv _ hz⟩⟩⟩

instance instFactGaugeChangeCovariance [Fact WarpedFrameFormulas] [Fact InvariantUnderFiberTranslations] [Fact FrameChangeActionProperties] :
    Fact ConformalCoordChangeCovariance := ⟨conformalCoordChangeCovariance⟩

end MonopoleEquations
