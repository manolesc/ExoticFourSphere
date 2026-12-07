import MonopoleEquations.RadialAndCylinderGauges.RadialGaugeConstruction
open scoped ContDiff
open Metric
noncomputable section
namespace MonopoleEquations

open RadialGaugeOnDisc PlanarFieldEquations in
theorem exists_radialGauge : ExistsRadialGauge := by
  intro z₀ ρ a b _ ha hb
  have hG := isSmoothUnitaryGauge_radialGauge ha hb
  have hA := contDiffOn_gaugeTransformComponent isOpen_ball hG.contDiffOn ha 1
  have hB := contDiffOn_gaugeTransformComponent isOpen_ball hG.contDiffOn hb Complex.I
  exact ⟨RadialGaugeOnDisc.radialGauge z₀ a b, hG, RadialGaugeOnDisc.radialGauge_apply_center,
    fun z hz => eq_radialIntegral_curvatureComponent_of_radial hA hB (fun w hw => gaugeTransformComponent_radialGauge_radial_eq_zero ha hb hw) hz⟩

instance instFactExistsRadialGauge : Fact ExistsRadialGauge := ⟨exists_radialGauge⟩

end MonopoleEquations
