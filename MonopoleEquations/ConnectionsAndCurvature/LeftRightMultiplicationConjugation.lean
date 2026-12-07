import MonopoleEquations.ConnectionsAndCurvature.LeftRightMultiplicationMatrix
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.SelfDualCurrentCovariance
open MonopoleEquations

set_option maxHeartbeats 1600000 in
theorem sum_selfDualFormCoeff_mul_leftRightMulMatrix_mul (p q : ℍ) (a : Fin 3) (k l : Fin 4) :
    ∑ i, ∑ j, selfDualFormCoeff a i j * leftRightMulMatrix p q i k * leftRightMulMatrix p q j l =
      (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) * ∑ b, conjImMatrix p a b * selfDualFormCoeff b k l := by
  fin_cases a <;> fin_cases k <;> fin_cases l <;>
    simp [selfDualFormCoeff, leftRightMulMatrix, conjImMatrix, quaternionCoords, imCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Fin.sum_univ_three, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem imCoords_conj_commutator (p z : ℍ) (a b : Fin 3) :
    (p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2) *
        imCoords (p * z * star p * imaginaryUnits a - imaginaryUnits a * (p * z * star p)) b =
      ∑ d, ∑ e, conjImMatrix p a d * conjImMatrix p b e * imCoords (z * imaginaryUnits d - imaginaryUnits d * z) e := by
  fin_cases a <;> fin_cases b <;>
    simp [conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three, Quaternion.re_mul,
      Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

end MonopoleEquations.SelfDualCurrentCovariance
