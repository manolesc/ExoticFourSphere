import Mathlib
import MonopoleEquations.RadialAndCylinderGauges.BranchedExtensionAndTypes
noncomputable section
namespace MonopoleEquations
namespace AdmissiblePathConstruction
open PlanarFieldEquations

def ThreeMulIsOddInt (x : ℝ) : Prop := ∃ J : ℤ, 3 * x = 2 * J + 1

def ThreeMulIsEvenInt (x : ℝ) : Prop := ∃ J : ℤ, 3 * x = 2 * J

lemma one_third_le_abs_of_threeMulIsOddInt {x : ℝ} (h : ThreeMulIsOddInt x) : 1 / 3 ≤ |x| := by
  obtain ⟨J, hJ⟩ := h
  rcases le_or_gt 0 J with hj | hj
  · have : (0 : ℝ) ≤ J := by exact_mod_cast hj
    rw [le_abs]; left; linarith
  · have : (J : ℝ) ≤ -1 := by exact_mod_cast (show J ≤ -1 by omega)
    rw [le_abs]; right; linarith

lemma one_third_le_abs_half_sub_add_sign_mul_of_parity (u v s : ℝ) (n : ℤ) (hs : IsSign s)
    (h : (ThreeMulIsOddInt (1 / 2 - u) ∧ ThreeMulIsEvenInt v) ∨ (ThreeMulIsEvenInt (1 / 2 - u) ∧ ThreeMulIsOddInt v)) :
    1 / 3 ≤ |1 / 2 - (u + s * v) + 2 * n| := by
  apply one_third_le_abs_of_threeMulIsOddInt
  rcases h with ⟨⟨J, hJ⟩, ⟨K, hK⟩⟩ | ⟨⟨J, hJ⟩, ⟨K, hK⟩⟩ <;> rcases hs with rfl | rfl
  · exact ⟨J - K + 3 * n, by push_cast; linarith⟩
  · exact ⟨J + K + 3 * n, by push_cast; linarith⟩
  · exact ⟨J - K - 1 + 3 * n, by push_cast; linarith⟩
  · exact ⟨J + K + 3 * n, by push_cast; linarith⟩

lemma int_cases_le_neg_two_or_neg_one_or_zero_or_one_le (n : ℤ) {P : Prop} (h1 : (n : ℝ) ≤ -2 → P) (h2 : (n : ℝ) = -1 → P)
    (h3 : (n : ℝ) = 0 → P) (h4 : 1 ≤ (n : ℝ) → P) : P := by
  rcases (by omega : n ≤ -2 ∨ n = -1 ∨ n = 0 ∨ 1 ≤ n) with h | h | h | h
  · exact h1 (by exact_mod_cast h)
  · exact h2 (by rw [h]; norm_num)
  · exact h3 (by rw [h]; norm_num)
  · exact h4 (by exact_mod_cast h)

lemma two_mul_eq_odd_or_half_le_abs_sub_odd (x : ℝ) (hx : x = 1 / 6 ∨ x = -1 / 6 ∨ x = 1 / 2 ∨ x = -1 / 2) (n : ℤ) :
    2 * x = 2 * n + 1 ∨ 1 / 2 ≤ |2 * x - (2 * n + 1)| := by
  refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;>
    rcases hx with rfl | rfl | rfl | rfl <;>
    first
    | (left; linarith)
    | (right; rw [le_abs]; first | (left; linarith) | (right; linarith))

lemma parity_and_values_of_mem_positiveClassTypes {y : Fin 4 → ℝ} (hy : y ∈ positiveClassTypes) :
    ((ThreeMulIsOddInt (1 / 2 - y 0) ∧ ThreeMulIsEvenInt (y 2) ∧ ThreeMulIsEvenInt (y 3) ∧ ThreeMulIsOddInt (1 / 2 - (-y 0 + 2 * y 1)) ∧
        ThreeMulIsOddInt (1 / 2 - (-y 0 - 2 * y 1))) ∨
      (ThreeMulIsEvenInt (1 / 2 - y 0) ∧ ThreeMulIsOddInt (y 2) ∧ ThreeMulIsOddInt (y 3) ∧ ThreeMulIsEvenInt (1 / 2 - (-y 0 + 2 * y 1)) ∧
        ThreeMulIsEvenInt (1 / 2 - (-y 0 - 2 * y 1)))) ∧
    (y 0 = 1 / 6 ∨ y 0 = -1 / 6 ∨ y 0 = 1 / 2 ∨ y 0 = -1 / 2) ∧ (y 1 = 1 / 6 ∨ y 1 = -1 / 2) := by
  obtain ⟨h | h, h1⟩ := hy
  · obtain ⟨h0, k, l, hk, hl⟩ := h
    refine ⟨Or.inl ⟨?_, ⟨k, by rw [hk]; ring⟩, ⟨l, by rw [hl]; ring⟩, ?_, ?_⟩, ?_, h1⟩ <;>
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp only [ThreeMulIsOddInt, ThreeMulIsEvenInt, h0, h1] <;>
      first
      | (norm_num; done)
      | (refine ⟨-2, ?_⟩; norm_num; done) | (refine ⟨-1, ?_⟩; norm_num; done)
      | (refine ⟨0, ?_⟩; norm_num; done) | (refine ⟨1, ?_⟩; norm_num; done)
      | (refine ⟨2, ?_⟩; norm_num; done) | (refine ⟨3, ?_⟩; norm_num; done)
  · obtain ⟨h0, k, l, hk, hl⟩ := h
    refine ⟨Or.inr ⟨?_, ⟨k, by rw [hk]; ring⟩, ⟨l, by rw [hl]; ring⟩, ?_, ?_⟩, ?_, h1⟩ <;>
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> simp only [ThreeMulIsOddInt, ThreeMulIsEvenInt, h0, h1] <;>
      first
      | (norm_num; done)
      | (refine ⟨-2, ?_⟩; norm_num; done) | (refine ⟨-1, ?_⟩; norm_num; done)
      | (refine ⟨0, ?_⟩; norm_num; done) | (refine ⟨1, ?_⟩; norm_num; done)
      | (refine ⟨2, ?_⟩; norm_num; done) | (refine ⟨3, ?_⟩; norm_num; done)

lemma admissibleExponentsAt_zero_of_mem_positiveClassTypes {y : Fin 4 → ℝ} (hy : y ∈ positiveClassTypes) : AdmissibleExponentsAt 0 y := by
  obtain ⟨hd, h0, h1⟩ := parity_and_values_of_mem_positiveClassTypes hy
  have hk : coneExponent 0 / 2 = 1 / 3 := by norm_num [coneExponent]
  refine ⟨by norm_num, fun n s hs => ?_, fun i hi n => ?_⟩
  · rw [hk]
    rcases hd with ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩
    · exact ⟨one_third_le_abs_half_sub_add_sign_mul_of_parity _ _ _ _ hs (Or.inl ⟨a, b⟩), one_third_le_abs_half_sub_add_sign_mul_of_parity _ _ _ _ hs (Or.inl ⟨a, c⟩),
        one_third_le_abs_half_sub_add_sign_mul_of_parity _ _ _ _ hs (Or.inl ⟨d, b⟩), one_third_le_abs_half_sub_add_sign_mul_of_parity _ _ _ _ hs (Or.inl ⟨e, b⟩)⟩
    · exact ⟨one_third_le_abs_half_sub_add_sign_mul_of_parity _ _ _ _ hs (Or.inr ⟨a, b⟩), one_third_le_abs_half_sub_add_sign_mul_of_parity _ _ _ _ hs (Or.inr ⟨a, c⟩),
        one_third_le_abs_half_sub_add_sign_mul_of_parity _ _ _ _ hs (Or.inr ⟨d, b⟩), one_third_le_abs_half_sub_add_sign_mul_of_parity _ _ _ _ hs (Or.inr ⟨e, b⟩)⟩
  · apply two_mul_eq_odd_or_half_le_abs_sub_odd
    rcases hi with rfl | rfl
    · exact h0
    · rcases h1 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))

end AdmissiblePathConstruction
end MonopoleEquations
