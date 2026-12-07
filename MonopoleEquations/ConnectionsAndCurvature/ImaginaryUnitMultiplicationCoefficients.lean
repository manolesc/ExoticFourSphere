import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace TensorSelfDualSplitting

def leftMulImagUnitCoeff : Fin 3 → Fin 4 → Fin 4 → ℤ :=
  ![![![0,1,0,0],![-1,0,0,0],![0,0,0,1],![0,0,-1,0]],
    ![![0,0,1,0],![0,0,0,-1],![-1,0,0,0],![0,1,0,0]],
    ![![0,0,0,1],![0,0,1,0],![0,-1,0,0],![-1,0,0,0]]]

def rightMulImagUnitCoeff : Fin 3 → Fin 4 → Fin 4 → ℤ :=
  ![![![0,1,0,0],![-1,0,0,0],![0,0,0,-1],![0,0,1,0]],
    ![![0,0,1,0],![0,0,0,1],![-1,0,0,0],![0,-1,0,0]],
    ![![0,0,0,1],![0,0,-1,0],![0,1,0,0],![-1,0,0,0]]]

theorem quaternionCoords_imaginaryUnits_mul_quaternionBasis (a : Fin 3) (i k : Fin 4) : quaternionCoords (imaginaryUnits a * quaternionBasis i) k = (leftMulImagUnitCoeff a i k : ℝ) := by
  fin_cases a <;> fin_cases i <;> fin_cases k <;>
    simp [quaternionCoords, imaginaryUnits, quaternionBasis, leftMulImagUnitCoeff, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem quaternionCoords_basis_mul_imaginaryUnit (a : Fin 3) (i k : Fin 4) : quaternionCoords (quaternionBasis i * imaginaryUnits a) k = (rightMulImagUnitCoeff a i k : ℝ) := by
  fin_cases a <;> fin_cases i <;> fin_cases k <;>
    simp [quaternionCoords, imaginaryUnits, quaternionBasis, rightMulImagUnitCoeff, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem imCoords_basis_mul_star_basis (a : Fin 3) (i j : Fin 4) : imCoords (quaternionBasis i * star (quaternionBasis j)) a = -(leftMulImagUnitCoeff a i j : ℝ) := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [imCoords, quaternionBasis, leftMulImagUnitCoeff, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem imCoords_star_basis_mul_basis (a : Fin 3) (i j : Fin 4) : imCoords (star (quaternionBasis i) * quaternionBasis j) a = (rightMulImagUnitCoeff a i j : ℝ) := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [imCoords, quaternionBasis, rightMulImagUnitCoeff, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem leftMulImagUnitCoeff_add_swap_eq_zero : ∀ a i j, leftMulImagUnitCoeff a i j + leftMulImagUnitCoeff a j i = 0 := by decide

theorem rightMulImagUnitCoeff_add_swap_eq_zero : ∀ a i j, rightMulImagUnitCoeff a i j + rightMulImagUnitCoeff a j i = 0 := by decide

theorem sum_leftMulImagUnitCoeff_mul_add_swap : ∀ a b i j, ∑ l, (leftMulImagUnitCoeff a i l * leftMulImagUnitCoeff b j l + leftMulImagUnitCoeff a j l * leftMulImagUnitCoeff b i l) =
    if i = j ∧ a = b then 2 else 0 := by decide

theorem sum_rightMulImagUnitCoeff_mul_add_swap : ∀ a b i j, ∑ l, (rightMulImagUnitCoeff a i l * rightMulImagUnitCoeff b j l + rightMulImagUnitCoeff a j l * rightMulImagUnitCoeff b i l) =
    if i = j ∧ a = b then 2 else 0 := by decide

theorem delta_add_sum_leftMulImagUnitCoeff_mul_add_swap : ∀ i j k l, (if i = k ∧ j = l then (1 : ℤ) else 0) + (if j = k ∧ i = l then 1 else 0) +
    ∑ a, (leftMulImagUnitCoeff a i k * leftMulImagUnitCoeff a j l + leftMulImagUnitCoeff a j k * leftMulImagUnitCoeff a i l) = if i = j ∧ k = l then 2 else 0 := by decide

theorem delta_add_sum_rightMulImagUnitCoeff_mul_add_swap : ∀ i j k l, (if i = k ∧ j = l then (1 : ℤ) else 0) + (if j = k ∧ i = l then 1 else 0) +
    ∑ a, (rightMulImagUnitCoeff a i k * rightMulImagUnitCoeff a j l + rightMulImagUnitCoeff a j k * rightMulImagUnitCoeff a i l) = if i = j ∧ k = l then 2 else 0 := by decide

end TensorSelfDualSplitting
end MonopoleEquations
