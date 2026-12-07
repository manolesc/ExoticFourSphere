import MonopoleEquations.GaugeRepresentations.HalfUnitQuaternionMatrix
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace TrifundamentalFactorSwap

set_option maxHeartbeats 1600000 in
theorem sum_matrixEntriesSqSum_moments_eq_three_mul_sq (A : Fin 4 → ℍ) : matrixEntriesSqSum (trifundamentalMomentFirst A) + matrixEntriesSqSum (trifundamentalMomentSecond A) + matrixEntriesSqSum (trifundamentalMomentThird A) = 3 * normSqSum A ^ 2 := by
  simp [matrixEntriesSqSum, normSqSum, trifundamentalMomentFirst, trifundamentalMomentSecond, trifundamentalMomentThird, quaternionMomentMatrix, inner_eq_re_mul_add_im_mul, norm_sq_eq_re_sq_add_im_sq, imaginaryUnits, quaternionBasis, quaternionCoords, Fin.sum_univ_three, quaternionMk_re, quaternionMk_imI, quaternionMk_imJ, quaternionMk_imK, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg]
  ring

end TrifundamentalFactorSwap
end MonopoleEquations
