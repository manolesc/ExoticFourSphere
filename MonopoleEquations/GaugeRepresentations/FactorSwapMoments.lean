import MonopoleEquations.GaugeRepresentations.HalfUnitQuaternionMatrix
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace TrifundamentalFactorSwap

theorem swapFirstSecondFactor_apply (A : QuaternionInnerProductSpace (Fin 4)) (m : Fin 4) : swapFirstSecondFactor A m = ∑ n, A n * halfUnitQuaternionMatrix m n := by
  rw [swapFirstSecondFactor_eq_action_halfUnitQuaternionMatrix]; rfl

set_option maxHeartbeats 1600000 in
theorem swapFirstSecondFactor_apply_coords (A : QuaternionInnerProductSpace (Fin 4)) : (fun m => swapFirstSecondFactor A m) = ![quaternionMk ((1/2 : ℝ) * ((A 0).re + (A 1).imI + (A 2).imJ + (A 3).imK)) ((1/2 : ℝ) * ((A 0).imI - (A 1).re + (A 2).imK - (A 3).imJ)) ((1/2 : ℝ) * ((A 0).imJ - (A 1).imK - (A 2).re + (A 3).imI)) ((1/2 : ℝ) * ((A 0).imK + (A 1).imJ - (A 2).imI - (A 3).re)),
    quaternionMk ((1/2 : ℝ) * (-(A 0).imI + (A 1).re + (A 2).imK - (A 3).imJ)) ((1/2 : ℝ) * ((A 0).re + (A 1).imI - (A 2).imJ - (A 3).imK)) ((1/2 : ℝ) * ((A 0).imK + (A 1).imJ + (A 2).imI + (A 3).re)) ((1/2 : ℝ) * (-(A 0).imJ + (A 1).imK - (A 2).re + (A 3).imI)),
    quaternionMk ((1/2 : ℝ) * (-(A 0).imJ - (A 1).imK + (A 2).re + (A 3).imI)) ((1/2 : ℝ) * (-(A 0).imK + (A 1).imJ + (A 2).imI - (A 3).re)) ((1/2 : ℝ) * ((A 0).re - (A 1).imI + (A 2).imJ - (A 3).imK)) ((1/2 : ℝ) * ((A 0).imI + (A 1).re + (A 2).imK + (A 3).imJ)),
    quaternionMk ((1/2 : ℝ) * (-(A 0).imK + (A 1).imJ - (A 2).imI + (A 3).re)) ((1/2 : ℝ) * ((A 0).imJ + (A 1).imK + (A 2).re + (A 3).imI)) ((1/2 : ℝ) * (-(A 0).imI - (A 1).re + (A 2).imK + (A 3).imJ)) ((1/2 : ℝ) * ((A 0).re - (A 1).imI - (A 2).imJ + (A 3).imK))] := by
  funext m
  fin_cases m <;> ext <;> simp [swapFirstSecondFactor_apply, halfUnitQuaternionMatrix, quaternionMk_re, quaternionMk_imI, quaternionMk_imJ, quaternionMk_imK, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

set_option maxHeartbeats 1600000 in
theorem trifundamentalMomentFirst_swapFirstSecondFactor (A : QuaternionInnerProductSpace (Fin 4)) : trifundamentalMomentFirst (fun m => swapFirstSecondFactor A m) = trifundamentalMomentSecond (fun m => A m) := by
  rw [swapFirstSecondFactor_apply_coords]
  funext k j
  fin_cases k <;> fin_cases j <;> simp [trifundamentalMomentFirst, trifundamentalMomentSecond, trifundamentalMomentThird, quaternionMomentMatrix, inner_eq_re_mul_add_im_mul, norm_sq_eq_re_sq_add_im_sq, imaginaryUnits, quaternionBasis, quaternionCoords, Fin.sum_univ_three, quaternionMk_re, quaternionMk_imI, quaternionMk_imJ, quaternionMk_imK, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg] <;> ring

set_option maxHeartbeats 1600000 in
theorem trifundamentalMomentSecond_swapFirstSecondFactor (A : QuaternionInnerProductSpace (Fin 4)) : trifundamentalMomentSecond (fun m => swapFirstSecondFactor A m) = trifundamentalMomentFirst (fun m => A m) := by
  rw [swapFirstSecondFactor_apply_coords]
  funext k j
  fin_cases k <;> fin_cases j <;> simp [trifundamentalMomentFirst, trifundamentalMomentSecond, trifundamentalMomentThird, quaternionMomentMatrix, inner_eq_re_mul_add_im_mul, norm_sq_eq_re_sq_add_im_sq, imaginaryUnits, quaternionBasis, quaternionCoords, Fin.sum_univ_three, quaternionMk_re, quaternionMk_imI, quaternionMk_imJ, quaternionMk_imK, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg] <;> ring

end TrifundamentalFactorSwap
end MonopoleEquations
