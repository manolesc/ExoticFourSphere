import MonopoleEquations.ConnectionsAndCurvature.LeftRightQuaternionMulKernel
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace LeftRightQuaternionMul

theorem det_eq_det_matrix_single (f : RealFourSpace →L[ℝ] RealFourSpace) :
    f.det = (Matrix.of fun m n : Fin 4 => f (EuclideanSpace.single n 1) m).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  congr 1

theorem leftRightMulCLM_single_apply (p q : ℍ) (m n : Fin 4) : leftRightMulCLM p q (EuclideanSpace.single n 1) m = leftRightMulMatrix p q m n := by
  simp [leftRightMulCLM]

theorem det_leftRightMulCLM_left (p : ℍ) : (leftRightMulCLM p 1).det = (p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2) ^ 2 := by
  rw [det_eq_det_matrix_single]
  have hM : (Matrix.of fun m n : Fin 4 => leftRightMulCLM p 1 (EuclideanSpace.single n 1) m) =
      !![p.re, -p.imI, -p.imJ, -p.imK; p.imI, p.re, -p.imK, p.imJ;
        p.imJ, p.imK, p.re, -p.imI; p.imK, -p.imJ, p.imI, p.re] := by
    ext m n; rw [Matrix.of_apply, leftRightMulCLM_single_apply]
    fin_cases m <;> fin_cases n <;>
      simp [leftRightMulMatrix, quaternionCoords, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  rw [hM]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, show (Fin.succAbove (1 : Fin 4) 2) = 3 from rfl, show (Fin.succAbove (2 : Fin 4) 2) = 3 from rfl, show (Fin.succAbove (3 : Fin 4) 2) = 2 from rfl]
  ring

theorem det_leftRightMulCLM_right (q : ℍ) : (leftRightMulCLM 1 q).det = (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) ^ 2 := by
  rw [det_eq_det_matrix_single]
  have hM : (Matrix.of fun m n : Fin 4 => leftRightMulCLM 1 q (EuclideanSpace.single n 1) m) =
      !![q.re, q.imI, q.imJ, q.imK; -q.imI, q.re, -q.imK, q.imJ;
        -q.imJ, q.imK, q.re, -q.imI; -q.imK, -q.imJ, q.imI, q.re] := by
    ext m n; rw [Matrix.of_apply, leftRightMulCLM_single_apply]
    fin_cases m <;> fin_cases n <;>
      simp [leftRightMulMatrix, quaternionCoords, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  rw [hM]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, show (Fin.succAbove (1 : Fin 4) 2) = 3 from rfl, show (Fin.succAbove (2 : Fin 4) 2) = 3 from rfl, show (Fin.succAbove (3 : Fin 4) 2) = 2 from rfl]
  ring

theorem det_leftRightMulCLM {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) : (leftRightMulCLM p q).det = 1 := by
  have h : leftRightMulCLM p q = leftRightMulCLM p 1 * leftRightMulCLM 1 q := by rw [← leftRightMulCLM_mul, mul_one, one_mul]
  rw [h, ContinuousLinearMap.det, ContinuousLinearMap.coe_mul, map_mul]
  change (leftRightMulCLM p 1).det * (leftRightMulCLM 1 q).det = 1
  rw [det_leftRightMulCLM_left, det_leftRightMulCLM_right, ← quaternion_norm_sq_eq_coords, ← quaternion_norm_sq_eq_coords, hp, hq]; norm_num

def quaternionConjCLM : RealFourSpace →L[ℝ] RealFourSpace := piLpCLM ![piLpProj ℝ 0, -piLpProj ℝ 1, -piLpProj ℝ 2, -piLpProj ℝ 3]

theorem quaternionConjCLM_quaternionCoordIsometry (x : ℍ) : quaternionConjCLM (quaternionCoordIsometry x) = quaternionCoordIsometry (star x) := by
  ext m; fin_cases m <;> simp [quaternionConjCLM]

theorem quaternionConjCLM_apply (v : RealFourSpace) : quaternionConjCLM v = quaternionCoordIsometry (star (quaternionCoordIsometry.symm v)) := by
  conv_lhs => rw [← quaternionCoordIsometry.apply_symm_apply v]
  exact quaternionConjCLM_quaternionCoordIsometry _

theorem det_quaternionConjCLM : quaternionConjCLM.det = -1 := by
  rw [det_eq_det_matrix_single]
  have hM : (Matrix.of fun m n : Fin 4 => quaternionConjCLM (EuclideanSpace.single n 1) m) =
      !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] := by
    ext m n; rw [Matrix.of_apply]
    fin_cases m <;> fin_cases n <;> simp [quaternionConjCLM]
  rw [hM]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, show (Fin.succAbove (1 : Fin 4) 2) = 3 from rfl, show (Fin.succAbove (2 : Fin 4) 2) = 3 from rfl, show (Fin.succAbove (3 : Fin 4) 2) = 2 from rfl]

end LeftRightQuaternionMul
end MonopoleEquations
