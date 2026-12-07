import MonopoleEquations.RadialAndCylinderGauges.RadialGaugeConstruction
import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
open scoped ContDiff
open Metric
noncomputable section
namespace MonopoleEquations

open RadialGaugeOnDisc PlanarFieldEquations in
theorem existsRadialGaugeOnPlane : ExistsRadialGaugeOnPlane := by
  intro a b ha hb
  have hball : ∀ z : ℂ, z ∈ ball (0 : ℂ) (‖z‖ + 1) := fun z => by simp
  refine ⟨RadialGaugeOnDisc.radialGauge 0 a b, ⟨?_, fun z _ => ?_⟩, RadialGaugeOnDisc.radialGauge_apply_center, fun z => ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun z _ => ⟨ball 0 (‖z‖ + 1), isOpen_ball, hball z, ?_⟩
    rw [Set.univ_inter]
    exact (RadialGaugeOnDisc.isSmoothUnitaryGauge_radialGauge (z₀ := 0) ha.contDiffOn hb.contDiffOn).contDiffOn
  · exact (RadialGaugeOnDisc.isSmoothUnitaryGauge_radialGauge (z₀ := 0) (ρ := ‖z‖ + 1) ha.contDiffOn hb.contDiffOn).mem_unitary z (hball z)
  · have h := RadialGaugeOnDisc.gaugeTransformComponent_radialGauge_radial_eq_zero (z₀ := 0) (ρ := ‖z‖ + 1) ha.contDiffOn hb.contDiffOn (hball z)
    simpa only [sub_zero] using h

instance instFactExistsRadialGaugeOnPlane : Fact ExistsRadialGaugeOnPlane := ⟨existsRadialGaugeOnPlane⟩

end MonopoleEquations
