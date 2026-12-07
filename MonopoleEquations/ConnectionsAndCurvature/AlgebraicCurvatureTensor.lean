import Mathlib

noncomputable section
namespace MonopoleEquations
namespace WedgePairingCalculus

section
variable (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)

def selfDualCoords (F : Fin 4 → Fin 4 → ℝ) : Fin 3 → ℝ := ![F 0 1 + F 2 3, F 0 2 + F 3 1, F 0 3 + F 1 2]
def antiSelfDualCoords (F : Fin 4 → Fin 4 → ℝ) : Fin 3 → ℝ := ![F 0 1 - F 2 3, F 0 2 - F 3 1, F 0 3 - F 1 2]
def curvatureMixedDualityBlock (a b : Fin 3) : ℝ := antiSelfDualCoords (fun k l => selfDualCoords (fun i j => R i j k l) a) b
def contractionTracelessPart (j k : Fin 4) : ℝ := ∑ i, R i j k i - if j = k then (∑ m, ∑ i, R i m m i) / 4 else 0

structure IsAlgebraicCurvatureTensor : Prop where
  skew_left : ∀ i j k l, R j i k l = -R i j k l
  skew_right : ∀ i j k l, R i j l k = -R i j k l
  pair_symm : ∀ i j k l, R i j k l = R k l i j
  cyclic_sum_eq_zero : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0

variable {R}
theorem IsAlgebraicCurvatureTensor.antisymm_left_of_lt (h : IsAlgebraicCurvatureTensor R) {i j : Fin 4} (k l : Fin 4) (hij : j < i) : R i j k l = -R j i k l :=
  h.skew_left j i k l
theorem IsAlgebraicCurvatureTensor.antisymm_right_of_lt (h : IsAlgebraicCurvatureTensor R) (i j : Fin 4) {k l : Fin 4} (hkl : l < k) : R i j k l = -R i j l k :=
  h.skew_right i j l k
theorem IsAlgebraicCurvatureTensor.apply_diag_left_eq_zero (h : IsAlgebraicCurvatureTensor R) (j k l : Fin 4) : R j j k l = 0 := by
  have := h.skew_left j j k l; linarith
theorem IsAlgebraicCurvatureTensor.apply_diag_right_eq_zero (h : IsAlgebraicCurvatureTensor R) (i j l : Fin 4) : R i j l l = 0 := by
  have := h.skew_right i j l l; linarith
theorem IsAlgebraicCurvatureTensor.pair_symm_of_lt (h : IsAlgebraicCurvatureTensor R) {i j k l : Fin 4} (_ : i < j) (_ : k < l) (_ : k < i ∨ (k = i ∧ l < j)) :
    R i j k l = R k l i j := h.pair_symm i j k l
theorem IsAlgebraicCurvatureTensor.cyclic_zero_three_one_two (h : IsAlgebraicCurvatureTensor R) : R 0 3 1 2 = R 0 2 1 3 - R 0 1 2 3 := by
  linarith [h.cyclic_sum_eq_zero 0 1 2 3, h.pair_symm 1 2 0 3, h.skew_left 0 2 1 3]

theorem sum_sq_mixedDualityBlock_eq_sum_sq_contractionTracelessPart (h : IsAlgebraicCurvatureTensor R) : ∑ a, ∑ b, curvatureMixedDualityBlock R a b ^ 2 = ∑ j, ∑ k, contractionTracelessPart R j k ^ 2 := by
  simp [curvatureMixedDualityBlock, contractionTracelessPart, selfDualCoords, antiSelfDualCoords, Fin.sum_univ_four, Fin.sum_univ_three]
  simp (disch := decide) only [h.antisymm_left_of_lt, h.antisymm_right_of_lt, h.apply_diag_left_eq_zero, h.apply_diag_right_eq_zero, h.pair_symm_of_lt, h.cyclic_zero_three_one_two]
  ring

theorem curvatureMixedDualityBlock_one_two_eq_zero_of_invariant (h : IsAlgebraicCurvatureTensor R) (hJ : ∀ i j, R i j 0 2 + R i j 3 1 = 0)
    (hK : ∀ i j, R i j 0 3 + R i j 1 2 = 0) (b : Fin 3) : curvatureMixedDualityBlock R 1 b = 0 ∧ curvatureMixedDualityBlock R 2 b = 0 := by
  have cJ : ∀ k l, R 0 2 k l + R 3 1 k l = 0 := fun k l => by
    rw [h.pair_symm 0 2, h.pair_symm 3 1]; exact hJ k l
  have cK : ∀ k l, R 0 3 k l + R 1 2 k l = 0 := fun k l => by
    rw [h.pair_symm 0 3, h.pair_symm 1 2]; exact hK k l
  fin_cases b <;> simp [curvatureMixedDualityBlock, selfDualCoords, antiSelfDualCoords, cJ, cK]

theorem antiSelfDualPart_symplecticContraction (h : IsAlgebraicCurvatureTensor R) (b : Fin 3) :
    antiSelfDualCoords (fun i j => (R i j 0 1 + R i j 2 3) / 2) b = curvatureMixedDualityBlock R 0 b / 2 := by
  fin_cases b <;> simp [curvatureMixedDualityBlock, selfDualCoords, antiSelfDualCoords] <;> simp (disch := decide) only [h.antisymm_left_of_lt, h.antisymm_right_of_lt, h.apply_diag_left_eq_zero, h.apply_diag_right_eq_zero, h.pair_symm_of_lt, h.cyclic_zero_three_one_two] <;> ring

theorem sum_sq_selfDualBlock_eq_sum_sq_contractionTracelessPart_div_four (h : IsAlgebraicCurvatureTensor R) (hJ : ∀ i j, R i j 0 2 + R i j 3 1 = 0)
    (hK : ∀ i j, R i j 0 3 + R i j 1 2 = 0) :
    ∑ b, antiSelfDualCoords (fun i j => (R i j 0 1 + R i j 2 3) / 2) b ^ 2 = (∑ j, ∑ k, contractionTracelessPart R j k ^ 2) / 4 := by
  rw [← sum_sq_mixedDualityBlock_eq_sum_sq_contractionTracelessPart h]
  simp only [antiSelfDualPart_symplecticContraction h, Fin.sum_univ_three, (curvatureMixedDualityBlock_one_two_eq_zero_of_invariant h hJ hK _).1, (curvatureMixedDualityBlock_one_two_eq_zero_of_invariant h hJ hK _).2]
  ring
end

end WedgePairingCalculus
end MonopoleEquations
