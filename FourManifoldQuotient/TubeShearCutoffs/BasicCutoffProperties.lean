import FourManifoldQuotient.TubeShearCutoffs.InterpolatedNorm
import FourManifoldQuotient.TubeShearCutoffs.CutoffOneSubEstimates

noncomputable section
namespace FourManifoldQuotient

open CutoffNearOne in
theorem basicCutoffProperties_holds : BasicCutoffProperties where
  eventually_isSmall := eventually_isSmall
  contDiff_smoothCutoff := contDiff_smoothCutoff
  smoothCutoff_mem_unitInterval := smoothCutoff_mem_Icc
  smoothCutoff_eq_one := smoothCutoff_eq_one_of_le_one
  smoothCutoff_eq_zero := smoothCutoff_eq_zero_of_two_le
  periodSqrt_sq := periodSqrt_sq
  contDiff_cutoffNearOne := contDiff_cutoffNearOne
  cutoffNearOne_eq_one := cutoffNearOne_eq_one_of_norm_sub_one_le
  cutoffNearOne_eq_zero := cutoffNearOne_eq_zero_of_le_norm_sub_one
  exists_abs_cutoffNearOne_sub_le := exists_abs_sub_cutoffNearOne_le_mul_dist
  continuous_interpolatedNorm := continuous_interpolatedNorm
  contDiffAt_interpolatedNorm := contDiffAt_interpolatedNorm
  interpolatedNorm_pos := interpolatedNorm_pos
  interpolatedNorm_le := interpolatedNorm_le
  half_cutoffRadius_le_interpolatedNorm := cutoffRadius_div_two_le_interpolatedNorm
  contDiffAt_cutoffOneSub_of_ne_zero := contDiffAt_cutoffOneSub
  cutoffOneSub_ne_zero := cutoffOneSub_ne_zero
  cutoffOneSub_eq_one_sub := cutoffOneSub_eq_one_sub
  cutoffOneSub_eq_one_of_norm_le := cutoffOneSub_eq_one_of_norm_le
  cutoffOneSub_eq_neg_of_le_norm := cutoffOneSub_eq_neg_of_le_norm
  norm_cutoffOneSub_bounds := norm_le_four_mul_norm_cutoffOneSub

instance instFactBasicCutoffProperties : Fact BasicCutoffProperties := ⟨basicCutoffProperties_holds⟩

end FourManifoldQuotient
