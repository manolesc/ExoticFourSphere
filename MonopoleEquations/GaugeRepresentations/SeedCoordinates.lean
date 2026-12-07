import MonopoleEquations.APrioriEstimates.OrbitTubularNeighborhood
import MonopoleEquations.GaugeRepresentations.SeedCoordinateSmallnessBound
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open QuaternionicOrbitMapInverse

theorem seedCoordinates_orbitMapInverse : SeedCoordinates orbitMapInverse sliceAdjointOperator smallnessConstant where
  constant_pos := smallnessConstant_pos
  leftInverse_quaternionicOrbitMap := orbitMapInverse_quaternionicOrbitMap
  rightInverse_quaternionicOrbitMap := quaternionicOrbitMap_orbitMapInverse
  reducedConnection_seed_eq_zero := quaternionMul_add_infinitesimalAction_eq_zero
  apply_quaternionMul_eq_sum := orbitMapInverse_quaternionMul
  reducedConnection_apply_eq_bracket_add_commutator := orbitMapInverse_quaternionMul_add_infinitesimalAction
  mem_normalSlice_iff := mem_normalSlice_iff
  reducedConnection_mem_normalSlice := quaternionMul_add_infinitesimalAction_mem_normalSlice
  map_bracket_diagonalImagUnit_comm := sliceAdjointOperator_bracket_comm
  sum_inner_polarizedMomentMap_eq_norm_sq := sum_inner_polarizedMomentMap_eq_norm_sq_of_mem
  sq_norm_first_le_polarizedMomentMap := fun φ hφ y hy =>
    (mul_le_mul_of_nonneg_right smallnessConstant_le_half (sq_nonneg _)).trans (half_norm_sq_orbitMapInverse_one_le_of_mem_normalSlice φ hφ y hy)
  sq_norm_second_third_le_polarizedMomentMap := fun φ =>
    (mul_le_mul_of_nonneg_right smallnessConstant_le_half (by positivity)).trans (half_norm_sq_orbitMapInverse_two_three_le φ)
  sq_norm_le_sum_inner_polarizedMomentMap := fun φ hφ =>
    (mul_le_mul_of_nonneg_right smallnessConstant_le_half (sq_nonneg _)).trans (half_norm_sq_le_sum_inner_scaled_momentMap_of_mem_normalSlice φ hφ)
  apply_sum_symbol_infinitesimalAction_eq := orbitMapInverse_sum_symbol
  norm_le_symbol_sum_of_near_seed := smallnessConstant_mul_norm_le_of_norm_sub_le

theorem existsSeedCoordinates : ExistsSeedCoordinates := ⟨orbitMapInverse, sliceAdjointOperator, smallnessConstant, seedCoordinates_orbitMapInverse⟩

instance instFactExistsSeedCoordinates : Fact ExistsSeedCoordinates := ⟨existsSeedCoordinates⟩

end MonopoleEquations
