import MonopoleEquations.GaugeRepresentations.ComplexCoordinateMatrices
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace ComplexCoordsAction

theorem complexCoords_mul_star (c g : ℍ) : quaternionComplexCoords (c * star g) = (rightMulStarMatrix g).mulVec (quaternionComplexCoords c) := by
  funext a; fin_cases a <;> apply Complex.ext <;>
    simp [quaternionComplexCoords, rightMulStarMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem rightMulStarMatrix_mul (g h : ℍ) : rightMulStarMatrix (g * h) = rightMulStarMatrix g * rightMulStarMatrix h := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [quaternionComplexCoords, rightMulStarMatrix, Matrix.mul_apply, Fin.sum_univ_two, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem rightMulStarMatrix_star (g : ℍ) : rightMulStarMatrix (star g) = (rightMulStarMatrix g).conjTranspose := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [quaternionComplexCoords, rightMulStarMatrix]

theorem det_rightMulStarMatrix (g : ℍ) : (rightMulStarMatrix g).det = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
  rw [quaternion_norm_sq_eq_coords, Matrix.det_fin_two]; push_cast; apply Complex.ext <;> simp [rightMulStarMatrix, quaternionComplexCoords, sq] <;> ring

theorem complexCoords_imaginaryUnits_zero_mul (c : ℍ) : quaternionComplexCoords (imaginaryUnits 0 * c) = Complex.I • quaternionComplexCoords c := by
  funext a; fin_cases a <;> apply Complex.ext <;> simp [quaternionComplexCoords, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem complexCoords_imaginaryUnits_one_mul (c : ℍ) : quaternionComplexCoords (imaginaryUnits 1 * c) = -complexSymplecticMatrix.mulVec (star (quaternionComplexCoords c)) := by
  funext a; fin_cases a <;> apply Complex.ext <;>
    simp [quaternionComplexCoords, imaginaryUnits, complexSymplecticMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem complexSymmetricMoment_mulVec_rightMulStarMatrix (g : ℍ) (y y' : Fin 2 → ℂ) :
    complexSymmetricMoment ((rightMulStarMatrix g).mulVec y) ((rightMulStarMatrix g).mulVec y') = fun k => ∑ l, (conjImMatrix g k l : ℂ) * complexSymmetricMoment y y' l := by
  funext k; fin_cases k <;> apply Complex.ext <;>
    simp [complexSymmetricMoment, rightMulStarMatrix, quaternionComplexCoords, conjImMatrix, imCoords, imaginaryUnits, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem dotProduct_complexSymmetricMoment (y y' w w' : Fin 2 → ℂ) :
    complexSymmetricMoment y y' ⬝ᵥ complexSymmetricMoment w w' = complexSymplecticForm y w * complexSymplecticForm y' w' + complexSymplecticForm y w' * complexSymplecticForm y' w := by
  simp only [complexSymmetricMoment, complexSymplecticForm, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination ((y 0 * y' 1 + y 1 * y' 0) * (w 0 * w' 1 + w 1 * w' 0) +
    (y 0 * y' 0 - y 1 * y' 1) * (w 0 * w' 0 - w 1 * w' 1)) * Complex.I_sq

theorem exists_eq_complexSymmetricMoment_of_dotProduct_self_eq_zero (n : Fin 3 → ℂ) (h : n ⬝ᵥ n = 0) : ∃ y, n = complexSymmetricMoment y y := by
  have hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using h
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((n 1 - Complex.I * n 2) / 2) two_pos
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq ((n 1 + Complex.I * n 2) / 2) two_pos
  have key : (-2 * Complex.I * a * b) ^ 2 = n 0 ^ 2 := by
    have e : (-2 * Complex.I * a * b) ^ 2 = 4 * Complex.I ^ 2 * a ^ 2 * b ^ 2 := by ring
    rw [e, ha, hb]
    linear_combination (-1 : ℂ) * hn + (n 2 ^ 2 + n 1 ^ 2 - Complex.I ^ 2 * n 2 ^ 2) * Complex.I_sq
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 key with h1 | h1
  · refine ⟨![a, b], ?_⟩
    funext k; fin_cases k <;> simp [complexSymmetricMoment]
    · linear_combination (-1 : ℂ) * h1
    · linear_combination (-1 : ℂ) * ha - hb
    · linear_combination (-Complex.I) * ha + Complex.I * hb + n 2 * Complex.I_sq
  · refine ⟨![a, -b], ?_⟩
    funext k; fin_cases k <;> simp [complexSymmetricMoment]
    · linear_combination h1
    · linear_combination (-1 : ℂ) * ha - hb
    · linear_combination (-Complex.I) * ha + Complex.I * hb + n 2 * Complex.I_sq

end ComplexCoordsAction
end MonopoleEquations
