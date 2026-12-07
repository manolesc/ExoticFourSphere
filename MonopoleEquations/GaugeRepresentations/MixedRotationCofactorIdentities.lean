import MonopoleEquations.GaugeRepresentations.TrifundamentalRotationMatrices
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace TrifundamentalMomentMatrices

def cofactorMatrix (N : Fin 3 → Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![N 1 1 * N 2 2 - N 1 2 * N 2 1, -(N 1 0 * N 2 2 - N 1 2 * N 2 0), N 1 0 * N 2 1 - N 1 1 * N 2 0],
    ![-(N 0 1 * N 2 2 - N 0 2 * N 2 1), N 0 0 * N 2 2 - N 0 2 * N 2 0, -(N 0 0 * N 2 1 - N 0 1 * N 2 0)],
    ![N 0 1 * N 1 2 - N 0 2 * N 1 1, -(N 0 0 * N 1 2 - N 0 2 * N 1 0), N 0 0 * N 1 1 - N 0 1 * N 1 0]]

def sumSqEntries (x : Fin 4 → Fin 4 → ℝ) : ℝ := ∑ m, ∑ c, x m c ^ 2

theorem matrixEntriesSqSum_conjugateMixedRotationMatrix (x : Fin 4 → Fin 4 → ℝ) : matrixEntriesSqSum (conjugateMixedRotationMatrix x) = matrixEntriesSqSum (mixedRotationMatrixDiff x) := by
  simp [matrixEntriesSqSum, conjugateMixedRotationMatrix, mixedRotationMatrixDiff, Fin.sum_univ_three]; ring

theorem sum_rotationMatrixSum_mul_mixedRotationMatrixSum (x : Fin 4 → Fin 4 → ℝ) (i j : Fin 3) :
    ∑ k, rotationMatrixSum x k i * mixedRotationMatrixSum x k j = -sumSqEntries x * conjugateMixedRotationMatrix x i j + cofactorMatrix (conjugateMixedRotationMatrix x) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [rotationMatrixSum, mixedRotationMatrixSum, conjugateMixedRotationMatrix, cofactorMatrix, sumSqEntries, Fin.sum_univ_three, Fin.sum_univ_four] <;> ring

theorem rowInner_sub_rowInner_eq_ite_sum_sq_div_three (x : Fin 4 → Fin 4 → ℝ) (i k : Fin 3) :
    ∑ l, rotationMatrixSum x i l * rotationMatrixSum x k l - ∑ l, mixedRotationMatrixDiff x i l * mixedRotationMatrixDiff x k l =
      if i = k then (matrixEntriesSqSum (rotationMatrixSum x) - matrixEntriesSqSum (mixedRotationMatrixDiff x)) / 3 else 0 := by
  fin_cases i <;> fin_cases k <;>
    simp [rotationMatrixSum, mixedRotationMatrixDiff, matrixEntriesSqSum, Fin.sum_univ_three] <;> ring

end TrifundamentalMomentMatrices
end MonopoleEquations
