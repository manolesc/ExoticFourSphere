import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
import MonopoleEquations.RadialAndCylinderGauges.NormPowFourIntegralBound
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations

theorem dbarL2Estimates : DbarIntegralIdentities :=
  ⟨DbarL2Estimates.integral_derivAlongReal_add_derivAlongImag_eq_zero, fun _ _ _ _ J hJ f hf hc => DbarL2Estimates.integral_norm_dbar_sq_eq J hJ f hf hc,
    fun _ _ _ _ f hf hc => DbarL2Estimates.integral_norm_pow_four_le f hf hc⟩

instance instFactDelBarSquareIntegrable : Fact DbarIntegralIdentities := ⟨dbarL2Estimates⟩

end MonopoleEquations
