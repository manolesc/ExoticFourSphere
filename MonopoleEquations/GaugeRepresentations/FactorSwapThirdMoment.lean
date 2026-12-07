import MonopoleEquations.GaugeRepresentations.FactorSwapMoments
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace TrifundamentalFactorSwap

set_option maxHeartbeats 1600000 in
theorem trifundamentalMomentThird_swapFirstSecondFactor (A : QuaternionInnerProductSpace (Fin 4)) : trifundamentalMomentThird (fun m => swapFirstSecondFactor A m) = trifundamentalMomentThird (fun m => A m) := by
  rw [swapFirstSecondFactor_apply_coords]
  funext k j
  fin_cases k <;> fin_cases j <;> simp [trifundamentalMomentFirst, trifundamentalMomentSecond, trifundamentalMomentThird, quaternionMomentMatrix, inner_eq_re_mul_add_im_mul, norm_sq_eq_re_sq_add_im_sq, imaginaryUnits, quaternionBasis, quaternionCoords, Fin.sum_univ_three, quaternionMk_re, quaternionMk_imI, quaternionMk_imJ, quaternionMk_imK, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg] <;> ring

set_option maxHeartbeats 1600000 in
theorem normSqSum_swapFirstSecondFactor (A : QuaternionInnerProductSpace (Fin 4)) : normSqSum (fun m => swapFirstSecondFactor A m) = normSqSum (fun m => A m) := by
  rw [swapFirstSecondFactor_apply_coords]
  simp [normSqSum, trifundamentalMomentFirst, trifundamentalMomentSecond, trifundamentalMomentThird, quaternionMomentMatrix, inner_eq_re_mul_add_im_mul, norm_sq_eq_re_sq_add_im_sq, imaginaryUnits, quaternionBasis, quaternionCoords, Fin.sum_univ_three, quaternionMk_re, quaternionMk_imI, quaternionMk_imJ, quaternionMk_imK, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg]
  ring

end TrifundamentalFactorSwap
end MonopoleEquations
