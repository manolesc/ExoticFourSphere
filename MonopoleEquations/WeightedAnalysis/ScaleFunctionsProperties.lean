import MonopoleEquations.WeightedAnalysis.RadialWeightIntegrability
open scoped Topology ContDiff
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane PuncturedPlaneRadialProfiles

theorem scaleFunctionsProperties : ScaleFunctionsProperties :=
  ⟨contDiff_cutoff, fun z => ⟨cutoff_nonneg z, cutoff_le_one z, cutoff_eq_one_of_norm_le, cutoff_eq_zero_of_one_le_norm⟩,
    fun z => ⟨lengthScale_pos z, lengthScale_le_one z, one_le_slowWeight z, cutoff_neg z, lengthScale_neg z, slowWeight_neg z,
      fun h => ⟨lengthScale_eq_one_of_one_le_norm h, norm_le_slowWeight z, by rw [slowWeight_eq_sqrt_of_one_le_norm h]; exact sqrt_one_add_norm_sq_le_one_add_norm z⟩⟩,
    fun z hz => ⟨lengthScale_le_two_mul_norm_of_ne_zero hz, min_norm_one_le_lengthScale_of_ne_zero hz, fun h => ⟨lengthScale_eq_norm_of_norm_le h hz, one_sub_log_norm_le_slowWeight h, slowWeight_le_two_sub_log_norm h⟩⟩,
    ⟨6, fun _ hz w h => mem_puncturedPlane_and_comparable_of_norm_sub_le hz w h⟩, isWeight_lengthScale, isWeight_slowWeight, isScaledDerivBounded_fderiv_lengthScale, isScaledDerivBounded_lengthScale_smul_fderiv_slowWeight, isCompact_slowWeight_sublevel,
    integrable_slowWeight_rpow_div_lengthScale_sq, fun a ha p => exists_rpow_norm_le_mul_slowWeight_rpow a ha p, isScaledDerivBounded_re_div_norm, isScaledDerivBounded_im_div_norm⟩

instance instFactScaleFunctionsProperties : Fact ScaleFunctionsProperties := ⟨scaleFunctionsProperties⟩
end MonopoleEquations
