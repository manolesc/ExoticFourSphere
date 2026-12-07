import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
import MonopoleEquations.GaugeRepresentations.ConjugationLiftsAndKernels
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace QuaternionRotationMatrix

def rotationMatrix (a b c d : ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2, 2 * (b * c - a * d), 2 * (b * d + a * c)],
    ![2 * (b * c + a * d), a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2, 2 * (c * d - a * b)],
    ![2 * (b * d - a * c), 2 * (c * d + a * b), a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2]]

theorem conjImMatrix_eq_rotationMatrix (g : ℍ) (k l : Fin 3) : conjImMatrix g k l = rotationMatrix g.re g.imI g.imJ g.imK k l := by
  fin_cases k <;> fin_cases l <;>
    simp [conjImMatrix, imCoords, imaginaryUnits, rotationMatrix, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] <;> ring

theorem conjImMatrix_mul_transpose_eq_one (g : ℍ) (hg : ‖g‖ = 1) :
    Matrix.of (conjImMatrix g) * (Matrix.of (conjImMatrix g)).transpose = 1 := by
  have hN : g.re ^ 2 + g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2 = 1 := by rw [← quaternion_norm_sq_eq_coords, hg]; norm_num
  ext k l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three, conjImMatrix_eq_rotationMatrix]
  fin_cases k <;> fin_cases l <;> simp [rotationMatrix] <;>
    first
    | ring1
    | linear_combination (g.re ^ 2 + g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2 + 1) * hN

theorem det_conjImMatrix_eq_one (g : ℍ) (hg : ‖g‖ = 1) : (Matrix.of (conjImMatrix g)).det = 1 := by
  have hN : g.re ^ 2 + g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2 = 1 := by rw [← quaternion_norm_sq_eq_coords, hg]; norm_num
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, conjImMatrix_eq_rotationMatrix]
  simp [rotationMatrix]
  linear_combination ((g.re ^ 2 + g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2) ^ 2 +
    (g.re ^ 2 + g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2) + 1) * hN

theorem conjImMatrix_eq_one_iff (g : ℍ) (hg : ‖g‖ = 1) :
    (∀ k l, conjImMatrix g k l = if k = l then 1 else 0) ↔ g = 1 ∨ g = -1 := by
  have hN : g.re ^ 2 + g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2 = 1 := by rw [← quaternion_norm_sq_eq_coords, hg]; norm_num
  constructor
  · intro h
    have h0 := h 0 0
    have h1 := h 1 1
    have h2 := h 2 2
    simp only [conjImMatrix_eq_rotationMatrix] at h0 h1 h2
    simp [rotationMatrix] at h0 h1 h2
    have ha : g.re ^ 2 = 1 := by linear_combination (h0 + h1 + h2 + hN) / 4
    have hb : g.imI ^ 2 + g.imJ ^ 2 + g.imK ^ 2 = 0 := by linear_combination hN - ha
    have hb1 : g.imI = 0 := by nlinarith [sq_nonneg g.imI, sq_nonneg g.imJ, sq_nonneg g.imK]
    have hb2 : g.imJ = 0 := by nlinarith [sq_nonneg g.imI, sq_nonneg g.imJ, sq_nonneg g.imK]
    have hb3 : g.imK = 0 := by nlinarith [sq_nonneg g.imI, sq_nonneg g.imJ, sq_nonneg g.imK]
    have hf : (g.re - 1) * (g.re + 1) = 0 := by linear_combination ha
    rcases mul_eq_zero.mp hf with e | e
    · left; ext <;> simp [hb1, hb2, hb3] <;> linarith
    · right; ext <;> simp [hb1, hb2, hb3] <;> linarith
  · rintro (e | e) k l <;> subst e <;> fin_cases k <;> fin_cases l <;> simp [conjImMatrix_eq_rotationMatrix, rotationMatrix]

end QuaternionRotationMatrix
open QuaternionRotationMatrix

theorem conjImMatrixKernelSign_holds : ConjImMatrixKernelSign := fun g hg => ⟨conjImMatrix_mul_transpose_eq_one g hg, det_conjImMatrix_eq_one g hg, conjImMatrix_eq_one_iff g hg⟩
instance instFactConjImMatrixKernelSign : Fact ConjImMatrixKernelSign := ⟨conjImMatrixKernelSign_holds⟩

namespace QuaternionRotationMatrix

theorem exists_conjImMatrix_eq_of_trace_pos (O : Matrix (Fin 3) (Fin 3) ℝ) (hr : O * O.transpose = 1) (hd : O.det = 1)
    (hpos : 0 < 1 + O 0 0 + O 1 1 + O 2 2) : ∃ g : ℍ, ‖g‖ = 1 ∧ ∀ k l, conjImMatrix g k l = O k l := by
  have hc : O.transpose * O = 1 := mul_eq_one_comm.mp hr
  have ha : O.adjugate = O.transpose := by
    calc O.adjugate = (O.transpose * O) * O.adjugate := by rw [hc, Matrix.one_mul]
      _ = O.transpose * (O * O.adjugate) := by rw [Matrix.mul_assoc]
      _ = O.transpose := by rw [Matrix.mul_adjugate, hd, one_smul, Matrix.mul_one]
  have R := fun i j => congrFun (congrFun hr i) j
  have C := fun i j => congrFun (congrFun hc i) j
  have A := fun i j => congrFun (congrFun ha i) j
  have hr00 := R 0 0
  have hc00 := C 0 0
  have hr11 := R 1 1
  have hc11 := C 1 1
  have hr22 := R 2 2
  have hc22 := C 2 2
  have hr01 := R 0 1
  have hc01 := C 0 1
  have hr02 := R 0 2
  have hc02 := C 0 2
  have hr12 := R 1 2
  have hc12 := C 1 2
  have ha00 := A 0 0
  have ha01 := A 0 1
  have ha02 := A 0 2
  have ha10 := A 1 0
  have ha11 := A 1 1
  have ha12 := A 1 2
  have ha20 := A 2 0
  have ha21 := A 2 1
  have ha22 := A 2 2
  simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.adjugate_fin_three] at hr00 hc00 hr11 hc11 hr22 hc22 hr01 hc01 hr02 hc02 hr12 hc12 ha00 ha01 ha02 ha10 ha11 ha12 ha20 ha21 ha22
  have m11 : (O 2 1 - O 1 2) ^ 2 = (1 + O 0 0 + O 1 1 + O 2 2) * (1 + O 0 0 - O 1 1 - O 2 2) := by
    linear_combination (-1) * hc00 + hr11 + hr22 + 2 * ha00
  have m22 : (O 0 2 - O 2 0) ^ 2 = (1 + O 0 0 + O 1 1 + O 2 2) * (1 - O 0 0 + O 1 1 - O 2 2) := by
    linear_combination hr00 - hc11 + hr22 + 2 * ha11
  have m33 : (O 1 0 - O 0 1) ^ 2 = (1 + O 0 0 + O 1 1 + O 2 2) * (1 - O 0 0 - O 1 1 + O 2 2) := by
    linear_combination hc00 + hc11 - hr22 + 2 * ha22
  have m12 : (O 2 1 - O 1 2) * (O 0 2 - O 2 0) = (1 + O 0 0 + O 1 1 + O 2 2) * (O 0 1 + O 1 0) := by
    linear_combination (-1) * hr01 - hc01 + ha01 + ha10
  have m13 : (O 2 1 - O 1 2) * (O 1 0 - O 0 1) = (1 + O 0 0 + O 1 1 + O 2 2) * (O 0 2 + O 2 0) := by
    linear_combination (-1) * hr02 - hc02 + ha02 + ha20
  have m23 : (O 0 2 - O 2 0) * (O 1 0 - O 0 1) = (1 + O 0 0 + O 1 1 + O 2 2) * (O 1 2 + O 2 1) := by
    linear_combination (-1) * hr12 - hc12 + ha12 + ha21
  obtain ⟨t, ht⟩ : ∃ t : ℝ, 4 * (1 + O 0 0 + O 1 1 + O 2 2) * t ^ 2 = 1 := by
    refine ⟨(2 * Real.sqrt (1 + O 0 0 + O 1 1 + O 2 2))⁻¹, ?_⟩
    rw [inv_pow, mul_pow, Real.sq_sqrt hpos.le]
    field_simp
    ring
  refine ⟨quaternionMk ((1 + O 0 0 + O 1 1 + O 2 2) * t) ((O 2 1 - O 1 2) * t) ((O 0 2 - O 2 0) * t) ((O 1 0 - O 0 1) * t), ?_, ?_⟩
  · apply QuaternionStarNorm.norm_eq_one_of_sum_sq_eq_one
    simp only [quaternionMk_re, quaternionMk_imI, quaternionMk_imJ, quaternionMk_imK]
    linear_combination t ^ 2 * (m11 + m22 + m33) + ht
  · intro k l
    rw [conjImMatrix_eq_rotationMatrix]
    simp only [quaternionMk_re, quaternionMk_imI, quaternionMk_imJ, quaternionMk_imK]
    fin_cases k <;> fin_cases l <;> simp [rotationMatrix]
    · linear_combination t ^ 2 * m11 - t ^ 2 * m22 - t ^ 2 * m33 + O 0 0 * ht
    · linear_combination 2 * t ^ 2 * m12 + O 0 1 * ht
    · linear_combination 2 * t ^ 2 * m13 + O 0 2 * ht
    · linear_combination 2 * t ^ 2 * m12 + O 1 0 * ht
    · linear_combination (-1) * t ^ 2 * m11 + t ^ 2 * m22 - t ^ 2 * m33 + O 1 1 * ht
    · linear_combination 2 * t ^ 2 * m23 + O 1 2 * ht
    · linear_combination 2 * t ^ 2 * m13 + O 2 0 * ht
    · linear_combination 2 * t ^ 2 * m23 + O 2 1 * ht
    · linear_combination (-1) * t ^ 2 * m11 - t ^ 2 * m22 + t ^ 2 * m33 + O 2 2 * ht

theorem exists_conjImMatrix_eq_of_trace_mul_pos (u : ℍ) (hu : ‖u‖ = 1) (O : Matrix (Fin 3) (Fin 3) ℝ) (hr : O * O.transpose = 1)
    (hd : O.det = 1) (hpos : 0 < 1 + (O * Matrix.of (conjImMatrix u)) 0 0 + (O * Matrix.of (conjImMatrix u)) 1 1 +
      (O * Matrix.of (conjImMatrix u)) 2 2) : ∃ g : ℍ, ‖g‖ = 1 ∧ ∀ k l, conjImMatrix g k l = O k l := by
  have hDD : Matrix.of (conjImMatrix u) * (Matrix.of (conjImMatrix u)).transpose = 1 := conjImMatrix_mul_transpose_eq_one u hu
  obtain ⟨g, hg, hgO⟩ := exists_conjImMatrix_eq_of_trace_pos (O * Matrix.of (conjImMatrix u))
    (by rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.of (conjImMatrix u)), hDD,
      Matrix.one_mul, hr])
    (by rw [Matrix.det_mul, hd, det_conjImMatrix_eq_one u hu, one_mul]) hpos
  refine ⟨g * star u, by rw [norm_mul, norm_star, hg, hu, one_mul], fun k l => ?_⟩
  have e : O * Matrix.of (conjImMatrix u) * (Matrix.of (conjImMatrix u)).transpose = O := by
    rw [Matrix.mul_assoc, hDD, Matrix.mul_one]
  rw [conjImMatrix_mul]
  simp_rw [hgO, conjImMatrix_star_apply_swap]
  conv_rhs => rw [← e]
  rw [Matrix.mul_apply]
  rfl

end QuaternionRotationMatrix

theorem conjImMatrixSurjective_holds : ConjImMatrixSurjective := by
  intro O hr hd
  have key := fun u hu hp => QuaternionRotationMatrix.exists_conjImMatrix_eq_of_trace_mul_pos u hu O hr hd hp
  have e0 : (O * Matrix.of (conjImMatrix 1)) 0 0 + (O * Matrix.of (conjImMatrix 1)) 1 1 + (O * Matrix.of (conjImMatrix 1)) 2 2
      = O 0 0 + O 1 1 + O 2 2 := by
    simp [Matrix.mul_apply, Fin.sum_univ_three, QuaternionRotationMatrix.conjImMatrix_eq_rotationMatrix, QuaternionRotationMatrix.rotationMatrix]
  have e1 : (O * Matrix.of (conjImMatrix (imaginaryUnits 0))) 0 0 + (O * Matrix.of (conjImMatrix (imaginaryUnits 0))) 1 1 +
      (O * Matrix.of (conjImMatrix (imaginaryUnits 0))) 2 2 = O 0 0 - O 1 1 - O 2 2 := by
    simp [Matrix.mul_apply, Fin.sum_univ_three, QuaternionRotationMatrix.conjImMatrix_eq_rotationMatrix, QuaternionRotationMatrix.rotationMatrix, imaginaryUnits]; ring
  have e2 : (O * Matrix.of (conjImMatrix (imaginaryUnits 1))) 0 0 + (O * Matrix.of (conjImMatrix (imaginaryUnits 1))) 1 1 +
      (O * Matrix.of (conjImMatrix (imaginaryUnits 1))) 2 2 = -O 0 0 + O 1 1 - O 2 2 := by
    simp [Matrix.mul_apply, Fin.sum_univ_three, QuaternionRotationMatrix.conjImMatrix_eq_rotationMatrix, QuaternionRotationMatrix.rotationMatrix, imaginaryUnits]; ring
  have e3 : (O * Matrix.of (conjImMatrix (imaginaryUnits 2))) 0 0 + (O * Matrix.of (conjImMatrix (imaginaryUnits 2))) 1 1 +
      (O * Matrix.of (conjImMatrix (imaginaryUnits 2))) 2 2 = -O 0 0 - O 1 1 + O 2 2 := by
    simp [Matrix.mul_apply, Fin.sum_univ_three, QuaternionRotationMatrix.conjImMatrix_eq_rotationMatrix, QuaternionRotationMatrix.rotationMatrix, imaginaryUnits]; ring
  by_cases h0 : 0 < 1 + O 0 0 + O 1 1 + O 2 2
  · exact key 1 (by simp) (by linarith)
  by_cases h1 : 0 < 1 + O 0 0 - O 1 1 - O 2 2
  · exact key (imaginaryUnits 0) (norm_imaginaryUnits 0) (by linarith)
  by_cases h2 : 0 < 1 - O 0 0 + O 1 1 - O 2 2
  · exact key (imaginaryUnits 1) (norm_imaginaryUnits 1) (by linarith)
  by_cases h3 : 0 < 1 - O 0 0 - O 1 1 + O 2 2
  · exact key (imaginaryUnits 2) (norm_imaginaryUnits 2) (by linarith)
  exfalso
  linarith

instance instFactConjImMatrixSurjective : Fact ConjImMatrixSurjective := ⟨conjImMatrixSurjective_holds⟩

end MonopoleEquations
