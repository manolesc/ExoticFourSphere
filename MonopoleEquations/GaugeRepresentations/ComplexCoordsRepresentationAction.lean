import MonopoleEquations.GaugeRepresentations.ComplexCoordinateMatrices
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
import MonopoleEquations.GaugeRepresentations.MatrixRepresentationCriterion
import MonopoleEquations.GaugeRepresentations.ComplexCoordsRightMultiplication
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace ComplexCoordsAction

def complexCoordsLinearMap : ℍ →ₗ[ℝ] (Fin 2 → ℂ) where
  toFun := quaternionComplexCoords
  map_add' x y := by funext a; fin_cases a <;> apply Complex.ext <;> simp [quaternionComplexCoords]
  map_smul' r x := by funext a; fin_cases a <;> apply Complex.ext <;> simp [quaternionComplexCoords]

theorem complexCoords_sum {ι : Type} (s : Finset ι) (f : ι → ℍ) : quaternionComplexCoords (∑ i ∈ s, f i) = ∑ i ∈ s, quaternionComplexCoords (f i) :=
  map_sum complexCoordsLinearMap f s

theorem complexCoords_smul (r : ℝ) (q : ℍ) : quaternionComplexCoords (r • q) = (r : ℂ) • quaternionComplexCoords q := by
  funext a; fin_cases a <;> apply Complex.ext <;> simp [quaternionComplexCoords]

theorem rightMulStarMatrix_eq_sum_quaternionCoords_smul (p : ℍ) : rightMulStarMatrix p = ∑ m, ((quaternionCoords p m : ℝ) : ℂ) • rightMulStarMatrix (quaternionBasis m) := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [rightMulStarMatrix, quaternionComplexCoords, quaternionCoords, quaternionBasis, Fin.sum_univ_four, Matrix.sum_apply]

theorem rightMulStarMatrix_conj_mul_complexSymplecticMatrix_apply (g y h : ℍ) (b c : Fin 2) : (rightMulStarMatrix (g * y * star h) * complexSymplecticMatrix) b c =
    ∑ y', ∑ z, rightMulStarMatrix g b y' * rightMulStarMatrix h c z * (rightMulStarMatrix y * complexSymplecticMatrix) y' z := by
  fin_cases b <;> fin_cases c <;> apply Complex.ext <;>
    simp [rightMulStarMatrix, quaternionComplexCoords, complexSymplecticMatrix, Matrix.mul_apply, Fin.sum_univ_two, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem trifundamentalTensor_rightMatrixAction (g₁ g₂ g₃ : ℍ) (A : QuaternionInnerProductSpace (Fin 4)) (a b c : Fin 2) :
    trifundamentalTensor (fun m => QuaternionInnerProductSpace.rightMatrixAction (trifundamentalHalfMatrix g₁ g₂ g₃) A m) a b c =
    ∑ x, ∑ y, ∑ z, rightMulStarMatrix g₁ a x * rightMulStarMatrix g₂ b y * rightMulStarMatrix g₃ c z * trifundamentalTensor (fun m => A m) x y z := by
  have h1 : ∀ m, quaternionComplexCoords (QuaternionInnerProductSpace.rightMatrixAction (trifundamentalHalfMatrix g₁ g₂ g₃) A m) a =
      ∑ n, (leftRightMulMatrix g₂ g₃ m n : ℂ) * ∑ x, rightMulStarMatrix g₁ a x * quaternionComplexCoords (A n) x := by
    intro m
    rw [QuaternionInnerProductSpace.rightMatrixAction_apply, complexCoords_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [trifundamentalHalfMatrix, mul_smul_comm, complexCoords_smul, complexCoords_mul_star]
    fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : ∀ n, ∑ m, (leftRightMulMatrix g₂ g₃ m n : ℂ) * (rightMulStarMatrix (quaternionBasis m) * complexSymplecticMatrix) b c =
      ∑ y, ∑ z, rightMulStarMatrix g₂ b y * rightMulStarMatrix g₃ c z * (rightMulStarMatrix (quaternionBasis n) * complexSymplecticMatrix) y z := by
    intro n
    rw [← rightMulStarMatrix_conj_mul_complexSymplecticMatrix_apply, rightMulStarMatrix_eq_sum_quaternionCoords_smul (g₂ * quaternionBasis n * star g₃)]
    simp [Finset.sum_mul, Matrix.sum_apply, leftRightMulMatrix]
  have h2' : ∀ n, ∑ m, (leftRightMulMatrix g₂ g₃ m n : ℂ) * (rightMulStarMatrix (quaternionBasis m) * complexSymplecticMatrix) b c =
      ∑ y, ∑ z, rightMulStarMatrix g₂ b y * rightMulStarMatrix g₃ c z * (rightMulStarMatrix (quaternionBasis n) * complexSymplecticMatrix) y z := h2
  simp only [Fin.sum_univ_two, Fin.sum_univ_four] at h2'
  unfold trifundamentalTensor
  simp only [h1]
  simp only [Fin.sum_univ_two, Fin.sum_univ_four]
  linear_combination
    (rightMulStarMatrix g₁ a 0 * quaternionComplexCoords (A 0) 0 + rightMulStarMatrix g₁ a 1 * quaternionComplexCoords (A 0) 1) * h2' 0 +
    (rightMulStarMatrix g₁ a 0 * quaternionComplexCoords (A 1) 0 + rightMulStarMatrix g₁ a 1 * quaternionComplexCoords (A 1) 1) * h2' 1 +
    (rightMulStarMatrix g₁ a 0 * quaternionComplexCoords (A 2) 0 + rightMulStarMatrix g₁ a 1 * quaternionComplexCoords (A 2) 1) * h2' 2 +
    (rightMulStarMatrix g₁ a 0 * quaternionComplexCoords (A 3) 0 + rightMulStarMatrix g₁ a 1 * quaternionComplexCoords (A 3) 1) * h2' 3

theorem bifundamentalPositiveCharge_rightMatrixAction (g₁ g₂ : ℍ) (z : ℂ) (R : QuaternionInnerProductSpace BifundamentalIndex) (a : Fin 2) (k : Fin 3) :
    bifundamentalPositiveCharge (fun i => QuaternionInnerProductSpace.rightMatrixAction (bifundamentalMatrix g₁ g₂ z) R i) a k =
      z * ∑ x, ∑ l, rightMulStarMatrix g₁ a x * conjImMatrix g₂ k l * bifundamentalPositiveCharge (fun i => R i) x l := by
  simp only [bifundamentalPositiveCharge, positiveChargePart, QuaternionInnerProductSpace.rightMatrixAction_apply, bifundamentalMatrix, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  fin_cases a <;> apply Complex.ext <;>
    simp [quaternionComplexCoords, complexMulMatrix, imaginaryUnits, rightMulStarMatrix, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem bifundamentalNegativeCharge_rightMatrixAction (g₁ g₂ : ℍ) (z : ℂ) (R : QuaternionInnerProductSpace BifundamentalIndex) (a : Fin 2) (k : Fin 3) :
    bifundamentalNegativeCharge (fun i => QuaternionInnerProductSpace.rightMatrixAction (bifundamentalMatrix g₁ g₂ z) R i) a k =
      star z * ∑ x, ∑ l, rightMulStarMatrix g₁ a x * conjImMatrix g₂ k l * bifundamentalNegativeCharge (fun i => R i) x l := by
  simp only [bifundamentalNegativeCharge, negativeChargePart, QuaternionInnerProductSpace.rightMatrixAction_apply, bifundamentalMatrix, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
  fin_cases a <;> apply Complex.ext <;>
    simp [quaternionComplexCoords, complexMulMatrix, imaginaryUnits, rightMulStarMatrix, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

end ComplexCoordsAction
end MonopoleEquations
