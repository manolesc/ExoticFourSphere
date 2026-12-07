import MonopoleEquations.ConnectionsAndCurvature.LeftRightMultiplicationConjugation
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.SelfDualCurrentCovariance
open MonopoleEquations

theorem sq_re_add_sq_imI_add_sq_imJ_add_sq_imK_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) : p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 = 1 := by
  rw [← quaternion_norm_sq_eq_coords, hp]; norm_num

theorem sum_selfDualFormCoeff_mul_leftRightMulMatrix_of_norm_left {p : ℍ} (q : ℍ) (hp : ‖p‖ = 1) (a : Fin 3) (i l : Fin 4) :
    ∑ j, selfDualFormCoeff a i j * leftRightMulMatrix p q j l = ∑ f, conjImMatrix p a f * ∑ m, leftRightMulMatrix p q i m * selfDualFormCoeff f m l := by
  have := selfDualFormCoeff_mul_leftRightMulMatrix p q a i l; rwa [sq_re_add_sq_imI_add_sq_imJ_add_sq_imK_of_norm_eq_one hp, one_mul] at this

theorem sum_sum_selfDualFormCoeff_leftRightMulMatrix_of_norm_right (p : ℍ) {q : ℍ} (hq : ‖q‖ = 1) (a : Fin 3) (k l : Fin 4) :
    ∑ i, ∑ j, selfDualFormCoeff a i j * leftRightMulMatrix p q i k * leftRightMulMatrix p q j l = ∑ b, conjImMatrix p a b * selfDualFormCoeff b k l := by
  rw [sum_selfDualFormCoeff_mul_leftRightMulMatrix_mul, sq_re_add_sq_imI_add_sq_imJ_add_sq_imK_of_norm_eq_one hq, one_mul]

theorem imCoords_commutator_conj_of_norm_eq_one {p : ℍ} (hp : ‖p‖ = 1) (z : ℍ) (a b : Fin 3) :
    imCoords (p * z * star p * imaginaryUnits a - imaginaryUnits a * (p * z * star p)) b =
      ∑ d, ∑ e, conjImMatrix p a d * conjImMatrix p b e * imCoords (z * imaginaryUnits d - imaginaryUnits d * z) e := by
  have := imCoords_conj_commutator p z a b; rwa [sq_re_add_sq_imI_add_sq_imJ_add_sq_imK_of_norm_eq_one hp, one_mul] at this

theorem conjImMatrix_zero_zero (p : ℍ) : conjImMatrix p 0 0 = p.re ^ 2 + p.imI ^ 2 - p.imJ ^ 2 - p.imK ^ 2 := by
  simp [conjImMatrix, imCoords, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]; ring

theorem conjImMatrix_zero_zero_cases_of_normalizesImagI {p : ℍ} (hN : NormalizesImagI p) (hp : ‖p‖ = 1) :
    (conjImMatrix p 0 0 = 1 ∧ p.imJ = 0 ∧ p.imK = 0) ∨ (conjImMatrix p 0 0 = -1 ∧ p.re = 0 ∧ p.imI = 0) := by
  have h := sq_re_add_sq_imI_add_sq_imJ_add_sq_imK_of_norm_eq_one hp
  rcases hN with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; refine ⟨?_, h1, h2⟩; rw [conjImMatrix_zero_zero, h1, h2]; rw [h1, h2] at h; linarith
  · right; refine ⟨?_, h1, h2⟩; rw [conjImMatrix_zero_zero, h1, h2]; rw [h1, h2] at h; linarith

theorem conjImMatrix_entries_of_normalizesImagI {p : ℍ} (hN : NormalizesImagI p) (hp : ‖p‖ = 1) :
    conjImMatrix p 0 1 = 0 ∧ conjImMatrix p 0 2 = 0 ∧ conjImMatrix p 0 0 ^ 2 = 1 ∧ conjImMatrix p 1 0 = 0 ∧ conjImMatrix p 2 0 = 0 := by
  rcases conjImMatrix_zero_zero_cases_of_normalizesImagI hN hp with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    first | (rw [h0]; norm_num) |
      simp [conjImMatrix, imCoords, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
        Quaternion.imK_mul, h1, h2]

theorem imaginaryUnits_zero_mul_of_normalizesImagI {p : ℍ} (hN : NormalizesImagI p) (hp : ‖p‖ = 1) : imaginaryUnits 0 * p = conjImMatrix p 0 0 • (p * imaginaryUnits 0) := by
  rcases conjImMatrix_zero_zero_cases_of_normalizesImagI hN hp with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rw [h0] <;> ext <;>
    simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, h1, h2]

theorem mul_imaginaryUnits_zero_mul_star_of_normalizesImagI {p : ℍ} (hN : NormalizesImagI p) (hp : ‖p‖ = 1) : p * imaginaryUnits 0 * star p = conjImMatrix p 0 0 • imaginaryUnits 0 := by
  obtain ⟨-, -, -, h10, h20⟩ := conjImMatrix_entries_of_normalizesImagI hN hp
  rw [mul_imaginaryUnits_mul_star, Fin.sum_univ_three, h10, h20]; simp

theorem mul_mul_star_re_imI_eq_zero_of_normalizesImagI {p K : ℍ} (hN : NormalizesImagI p) (h0 : K.re = 0) (h1 : K.imI = 0) :
    (p * K * star p).re = 0 ∧ (p * K * star p).imI = 0 := by
  rcases hN with ⟨a, b⟩ | ⟨a, b⟩ <;> constructor <;>
    simp [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, a, b, h0, h1]

theorem conjImMatrix_row_zero_bilinear_sum_of_normalizesImagI {p : ℍ} (hN : NormalizesImagI p) (hp : ‖p‖ = 1) (G : Fin 3 → Fin 3 → ℝ) :
    ∑ d, ∑ f, conjImMatrix p 0 d * conjImMatrix p 0 f * G d f = G 0 0 := by
  obtain ⟨h01, h02, h00, -, -⟩ := conjImMatrix_entries_of_normalizesImagI hN hp
  simp only [Fin.sum_univ_three, h01, h02]
  linear_combination G 0 0 * h00

theorem conjImMatrix_rows_one_two_bilinear_sum_of_normalizesImagI {p : ℍ} (hN : NormalizesImagI p) (hp : ‖p‖ = 1) (G : Fin 3 → Fin 3 → ℝ) :
    (∑ d, ∑ f, conjImMatrix p 1 d * conjImMatrix p 1 f * G d f) + ∑ d, ∑ f, conjImMatrix p 2 d * conjImMatrix p 2 f * G d f =
      G 1 1 + G 2 2 := by
  obtain ⟨h01, h02, h00, -, -⟩ := conjImMatrix_entries_of_normalizesImagI hN hp
  have o : ∀ d f : Fin 3, conjImMatrix p 0 d * conjImMatrix p 0 f + conjImMatrix p 1 d * conjImMatrix p 1 f + conjImMatrix p 2 d * conjImMatrix p 2 f =
      if d = f then 1 else 0 := fun d f => by
    rw [← QuaternionicActionDerivative.sum_conjImMatrix_mul_conjImMatrix_of_norm_eq_one hp d f, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, h01, h02]
  have o00 := o 0 0
  rw [if_pos rfl] at o00
  try simp only [h01, h02] at o00
  have o01 := o 0 1
  rw [if_neg (by decide)] at o01
  try simp only [h01, h02] at o01
  have o02 := o 0 2
  rw [if_neg (by decide)] at o02
  try simp only [h01, h02] at o02
  have o10 := o 1 0
  rw [if_neg (by decide)] at o10
  try simp only [h01, h02] at o10
  have o11 := o 1 1
  rw [if_pos rfl] at o11
  try simp only [h01, h02] at o11
  have o12 := o 1 2
  rw [if_neg (by decide)] at o12
  try simp only [h01, h02] at o12
  have o20 := o 2 0
  rw [if_neg (by decide)] at o20
  try simp only [h01, h02] at o20
  have o21 := o 2 1
  rw [if_neg (by decide)] at o21
  try simp only [h01, h02] at o21
  have o22 := o 2 2
  rw [if_pos rfl] at o22
  try simp only [h01, h02] at o22
  linear_combination G 0 0 * o00 + G 0 1 * o01 + G 0 2 * o02 + G 1 0 * o10 + G 1 1 * o11 + G 1 2 * o12 + G 2 0 * o20 + G 2 1 * o21 + G 2 2 * o22 - G 0 0 * h00

theorem sum_mul_transform_eq_of_orthonormal_fin_three (S : Fin 3 → Fin 3 → ℝ) (hS : ∀ e g, ∑ b, S b e * S b g = if e = g then 1 else 0)
    (x y : Fin 3 → ℝ) : ∑ b, (∑ e, S b e * x e) * (∑ g, S b g * y g) = ∑ e, x e * y e := by
  simp only [Fin.sum_univ_three]
  have h00 := hS 0 0
  rw [Fin.sum_univ_three, if_pos rfl] at h00
  have h01 := hS 0 1
  rw [Fin.sum_univ_three, if_neg (by decide)] at h01
  have h02 := hS 0 2
  rw [Fin.sum_univ_three, if_neg (by decide)] at h02
  have h10 := hS 1 0
  rw [Fin.sum_univ_three, if_neg (by decide)] at h10
  have h11 := hS 1 1
  rw [Fin.sum_univ_three, if_pos rfl] at h11
  have h12 := hS 1 2
  rw [Fin.sum_univ_three, if_neg (by decide)] at h12
  have h20 := hS 2 0
  rw [Fin.sum_univ_three, if_neg (by decide)] at h20
  have h21 := hS 2 1
  rw [Fin.sum_univ_three, if_neg (by decide)] at h21
  have h22 := hS 2 2
  rw [Fin.sum_univ_three, if_pos rfl] at h22
  linear_combination x 0 * y 0 * h00 + x 0 * y 1 * h01 + x 0 * y 2 * h02 + x 1 * y 0 * h10 + x 1 * y 1 * h11 + x 1 * y 2 * h12 + x 2 * y 0 * h20 + x 2 * y 1 * h21 + x 2 * y 2 * h22

theorem sum_mul_transform_eq_of_orthonormal_fin_four (R : Fin 4 → Fin 4 → ℝ) (hR : ∀ e g, ∑ b, R b e * R b g = if e = g then 1 else 0)
    (x y : Fin 4 → ℝ) : ∑ b, (∑ e, R b e * x e) * (∑ g, R b g * y g) = ∑ e, x e * y e := by
  simp only [Fin.sum_univ_four]
  have h00 := hR 0 0
  rw [Fin.sum_univ_four, if_pos rfl] at h00
  have h01 := hR 0 1
  rw [Fin.sum_univ_four, if_neg (by decide)] at h01
  have h02 := hR 0 2
  rw [Fin.sum_univ_four, if_neg (by decide)] at h02
  have h03 := hR 0 3
  rw [Fin.sum_univ_four, if_neg (by decide)] at h03
  have h10 := hR 1 0
  rw [Fin.sum_univ_four, if_neg (by decide)] at h10
  have h11 := hR 1 1
  rw [Fin.sum_univ_four, if_pos rfl] at h11
  have h12 := hR 1 2
  rw [Fin.sum_univ_four, if_neg (by decide)] at h12
  have h13 := hR 1 3
  rw [Fin.sum_univ_four, if_neg (by decide)] at h13
  have h20 := hR 2 0
  rw [Fin.sum_univ_four, if_neg (by decide)] at h20
  have h21 := hR 2 1
  rw [Fin.sum_univ_four, if_neg (by decide)] at h21
  have h22 := hR 2 2
  rw [Fin.sum_univ_four, if_pos rfl] at h22
  have h23 := hR 2 3
  rw [Fin.sum_univ_four, if_neg (by decide)] at h23
  have h30 := hR 3 0
  rw [Fin.sum_univ_four, if_neg (by decide)] at h30
  have h31 := hR 3 1
  rw [Fin.sum_univ_four, if_neg (by decide)] at h31
  have h32 := hR 3 2
  rw [Fin.sum_univ_four, if_neg (by decide)] at h32
  have h33 := hR 3 3
  rw [Fin.sum_univ_four, if_pos rfl] at h33
  linear_combination x 0 * y 0 * h00 + x 0 * y 1 * h01 + x 0 * y 2 * h02 + x 0 * y 3 * h03 + x 1 * y 0 * h10 + x 1 * y 1 * h11 + x 1 * y 2 * h12 + x 1 * y 3 * h13 + x 2 * y 0 * h20 + x 2 * y 1 * h21 + x 2 * y 2 * h22 + x 2 * y 3 * h23 + x 3 * y 0 * h30 + x 3 * y 1 * h31 + x 3 * y 2 * h32 + x 3 * y 3 * h33

theorem sum_vector_matrix_mul_swap (w : Fin 4 → ℝ) (M : Fin 4 → Fin 4 → ℝ) (Z : Fin 4 → ℝ) :
    ∑ j, w j * ∑ l, M j l * Z l = ∑ l, (∑ j, w j * M j l) * Z l := by
  simp only [Fin.sum_univ_four]; ring

theorem sum_bilinear_matrix_mul_swap (w M Z : Fin 4 → Fin 4 → ℝ) :
    ∑ i, ∑ j, w i j * ∑ l, ∑ m, M j l * M i m * Z l m =
      ∑ l, ∑ m, (∑ i, ∑ j, w i j * M i m * M j l) * Z l m := by
  simp only [Fin.sum_univ_four]; ring

theorem sum_mul_sum_mul_sum_rearrange (A : Fin 3 → ℝ) (C : Fin 4 → Fin 3 → Fin 3 → ℝ) (Wc : Fin 4 → Fin 3 → Fin 3 → ℝ) :
    ∑ e, ∑ j, (∑ d, A d * C j d e) * (∑ f, A f * Wc j e f) =
      ∑ d, ∑ f, A d * A f * ∑ j, ∑ e, C j d e * Wc j e f := by
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]; ring

end MonopoleEquations.SelfDualCurrentCovariance
