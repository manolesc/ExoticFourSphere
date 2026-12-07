import Mathlib
noncomputable section
namespace MonopoleEquations
namespace SelfDualFormCurvature

structure CurvatureSymmetries (r : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop where
  skew_left : ∀ i j k l, r j i k l = -r i j k l
  skew_right : ∀ i j k l, r i j l k = -r i j k l
  pair_symm : ∀ i j k l, r i j k l = r k l i j
  cyclic_sum_eq_zero : ∀ i j k l, r i j k l + r j k i l + r k i j l = 0

namespace CurvatureSymmetries
variable {r : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (h : CurvatureSymmetries r)
include h
theorem apply_one_zero_left (k l : Fin 4) : r 1 0 k l = -r 0 1 k l := h.skew_left 0 1 k l
theorem apply_one_zero_right (k l : Fin 4) : r k l 1 0 = -r k l 0 1 := h.skew_right k l 0 1
theorem apply_two_zero_left (k l : Fin 4) : r 2 0 k l = -r 0 2 k l := h.skew_left 0 2 k l
theorem apply_two_zero_right (k l : Fin 4) : r k l 2 0 = -r k l 0 2 := h.skew_right k l 0 2
theorem apply_three_zero_left (k l : Fin 4) : r 3 0 k l = -r 0 3 k l := h.skew_left 0 3 k l
theorem apply_three_zero_right (k l : Fin 4) : r k l 3 0 = -r k l 0 3 := h.skew_right k l 0 3
theorem apply_two_one_left (k l : Fin 4) : r 2 1 k l = -r 1 2 k l := h.skew_left 1 2 k l
theorem apply_two_one_right (k l : Fin 4) : r k l 2 1 = -r k l 1 2 := h.skew_right k l 1 2
theorem apply_three_one_left (k l : Fin 4) : r 3 1 k l = -r 1 3 k l := h.skew_left 1 3 k l
theorem apply_three_one_right (k l : Fin 4) : r k l 3 1 = -r k l 1 3 := h.skew_right k l 1 3
theorem apply_three_two_left (k l : Fin 4) : r 3 2 k l = -r 2 3 k l := h.skew_left 2 3 k l
theorem apply_three_two_right (k l : Fin 4) : r k l 3 2 = -r k l 2 3 := h.skew_right k l 2 3
theorem apply_zero_zero_left (k l : Fin 4) : r 0 0 k l = 0 := by linarith [h.skew_left 0 0 k l]
theorem apply_zero_zero_right (k l : Fin 4) : r k l 0 0 = 0 := by linarith [h.skew_right k l 0 0]
theorem apply_one_one_left (k l : Fin 4) : r 1 1 k l = 0 := by linarith [h.skew_left 1 1 k l]
theorem apply_one_one_right (k l : Fin 4) : r k l 1 1 = 0 := by linarith [h.skew_right k l 1 1]
theorem two_two_left_eq_zero (k l : Fin 4) : r 2 2 k l = 0 := by linarith [h.skew_left 2 2 k l]
theorem two_two_right_eq_zero (k l : Fin 4) : r k l 2 2 = 0 := by linarith [h.skew_right k l 2 2]
theorem three_three_left_eq_zero (k l : Fin 4) : r 3 3 k l = 0 := by linarith [h.skew_left 3 3 k l]
theorem three_three_right_eq_zero (k l : Fin 4) : r k l 3 3 = 0 := by linarith [h.skew_right k l 3 3]
theorem pair_swap_zero_two_zero_one : r 0 2 0 1 = r 0 1 0 2 := h.pair_symm _ _ _ _
theorem pair_swap_zero_three_zero_one : r 0 3 0 1 = r 0 1 0 3 := h.pair_symm _ _ _ _
theorem pair_swap_one_two_zero_one : r 1 2 0 1 = r 0 1 1 2 := h.pair_symm _ _ _ _
theorem pair_swap_one_three_zero_one : r 1 3 0 1 = r 0 1 1 3 := h.pair_symm _ _ _ _
theorem pair_swap_two_three_zero_one : r 2 3 0 1 = r 0 1 2 3 := h.pair_symm _ _ _ _
theorem pair_swap_zero_three_zero_two : r 0 3 0 2 = r 0 2 0 3 := h.pair_symm _ _ _ _
theorem pair_swap_one_two_zero_two : r 1 2 0 2 = r 0 2 1 2 := h.pair_symm _ _ _ _
theorem pair_swap_one_three_zero_two : r 1 3 0 2 = r 0 2 1 3 := h.pair_symm _ _ _ _
theorem pair_swap_two_three_zero_two : r 2 3 0 2 = r 0 2 2 3 := h.pair_symm _ _ _ _
theorem pair_swap_one_two_zero_three : r 1 2 0 3 = r 0 3 1 2 := h.pair_symm _ _ _ _
theorem pair_swap_one_three_zero_three : r 1 3 0 3 = r 0 3 1 3 := h.pair_symm _ _ _ _
theorem pair_swap_two_three_zero_three : r 2 3 0 3 = r 0 3 2 3 := h.pair_symm _ _ _ _
theorem pair_swap_one_three_one_two : r 1 3 1 2 = r 1 2 1 3 := h.pair_symm _ _ _ _
theorem pair_swap_two_three_one_two : r 2 3 1 2 = r 1 2 2 3 := h.pair_symm _ _ _ _
theorem pair_swap_two_three_one_three : r 2 3 1 3 = r 1 3 2 3 := h.pair_symm _ _ _ _
theorem zero_three_one_two_eq_cyclic_sub : r 0 3 1 2 = r 0 2 1 3 - r 0 1 2 3 := by
  linarith [h.cyclic_sum_eq_zero 0 1 2 3, h.pair_symm 1 2 0 3, h.skew_left 0 2 1 3]
end CurvatureSymmetries

structure IsSkew {M : Type} [AddCommGroup M] [Module ℝ M] (C : Fin 4 → Fin 4 → M) : Prop where
  swap_eq_neg : ∀ i j, C j i = -C i j

namespace IsSkew
variable {M : Type} [AddCommGroup M] [Module ℝ M] {C : Fin 4 → Fin 4 → M} (h : IsSkew C)
include h
theorem apply_self_eq_zero (i : Fin 4) : C i i = 0 := by
  have h1 := h.swap_eq_neg i i
  have h2 : (2 : ℝ) • C i i = 0 := by rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
theorem one_zero_eq_neg : C 1 0 = -C 0 1 := h.swap_eq_neg 0 1
theorem two_zero_eq_neg : C 2 0 = -C 0 2 := h.swap_eq_neg 0 2
theorem three_zero_eq_neg : C 3 0 = -C 0 3 := h.swap_eq_neg 0 3
theorem two_one_eq_neg : C 2 1 = -C 1 2 := h.swap_eq_neg 1 2
theorem three_one_eq_neg : C 3 1 = -C 1 3 := h.swap_eq_neg 1 3
theorem three_two_eq_neg : C 3 2 = -C 2 3 := h.swap_eq_neg 2 3
theorem zero_zero_eq_zero : C 0 0 = 0 := h.apply_self_eq_zero 0
theorem one_one_eq_zero : C 1 1 = 0 := h.apply_self_eq_zero 1
theorem two_two_eq_zero : C 2 2 = 0 := h.apply_self_eq_zero 2
theorem three_three_eq_zero : C 3 3 = 0 := h.apply_self_eq_zero 3
end IsSkew

end SelfDualFormCurvature
end MonopoleEquations
