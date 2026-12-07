import MonopoleEquations.RadialAndCylinderGauges.IteratedDerivativeGrowthBound
noncomputable section
namespace MonopoleEquations
open PlanarIteratedPartialDerivSum

theorem discSupInterpolationBounds_of_dbarL2Estimates [Fact DbarIntegralIdentities] : DiscSupInterpolationBounds := by
  obtain ⟨C, -, hC⟩ := sq_iteratedFDerivNorm_le_sum_integral_ball
  exact ⟨⟨C, hC⟩, exists_iteratedFDerivNorm_sq_le_mul_rpow Fact.out⟩

instance instFactDiscSupInterpolationBounds [Fact DbarIntegralIdentities] : Fact DiscSupInterpolationBounds := ⟨discSupInterpolationBounds_of_dbarL2Estimates⟩

end MonopoleEquations
