import Mathlib
import MonopoleEquations.RadialAndCylinderGauges.QuaternionExponentialUnitary
open scoped Quaternion
noncomputable section
namespace MonopoleEquations
namespace IsotropyCubeCriterion
open PlanarFieldEquations

def ThreeMulOddInt (x : ℝ) : Prop := ∃ J : ℤ, 3 * x = 2 * J + 1
def ThreeMulIsEvenInt (x : ℝ) : Prop := ∃ J : ℤ, 3 * x = 2 * J

lemma one_third_le_abs_of_threeMulOddInt {x : ℝ} (h : ThreeMulOddInt x) : 1 / 3 ≤ |x| := by
  obtain ⟨J, hJ⟩ := h
  rcases le_or_gt 0 J with hj | hj
  · have : (0 : ℝ) ≤ J := by exact_mod_cast hj
    rw [le_abs]; left; linarith
  · have : (J : ℝ) ≤ -1 := by exact_mod_cast (show J ≤ -1 by omega)
    rw [le_abs]; right; linarith

lemma one_third_le_abs_half_sub_add_two_mul_int_of_parity (u v s : ℝ) (n : ℤ) (hs : IsSign s)
    (h : (ThreeMulOddInt (1 / 2 - u) ∧ ThreeMulIsEvenInt v) ∨ (ThreeMulIsEvenInt (1 / 2 - u) ∧ ThreeMulOddInt v)) :
    1 / 3 ≤ |1 / 2 - (u + s * v) + 2 * n| := by
  apply one_third_le_abs_of_threeMulOddInt
  rcases h with ⟨⟨J, hJ⟩, ⟨K, hK⟩⟩ | ⟨⟨J, hJ⟩, ⟨K, hK⟩⟩ <;> rcases hs with rfl | rfl
  · exact ⟨J - K + 3 * n, by push_cast; linarith⟩
  · exact ⟨J + K + 3 * n, by push_cast; linarith⟩
  · exact ⟨J - K - 1 + 3 * n, by push_cast; linarith⟩
  · exact ⟨J + K + 3 * n, by push_cast; linarith⟩

lemma int_cases_le_neg_two_neg_one_zero_pos (n : ℤ) {P : Prop} (h1 : (n : ℝ) ≤ -2 → P) (h2 : (n : ℝ) = -1 → P)
    (h3 : (n : ℝ) = 0 → P) (h4 : 1 ≤ (n : ℝ) → P) : P := by
  rcases (by omega : n ≤ -2 ∨ n = -1 ∨ n = 0 ∨ 1 ≤ n) with h | h | h | h
  · exact h1 (by exact_mod_cast h)
  · exact h2 (by rw [h]; norm_num)
  · exact h3 (by rw [h]; norm_num)
  · exact h4 (by exact_mod_cast h)

lemma two_mul_eq_odd_or_half_le_abs_sub_odd (x : ℝ) (hx : x = 1 / 6 ∨ x = -1 / 6 ∨ x = 1 / 2 ∨ x = -1 / 2) (n : ℤ) :
    2 * x = 2 * n + 1 ∨ 1 / 2 ≤ |2 * x - (2 * n + 1)| := by
  refine int_cases_le_neg_two_neg_one_zero_pos n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;>
    rcases hx with rfl | rfl | rfl | rfl <;>
    first
    | (left; linarith)
    | (right; rw [le_abs]; first | (left; linarith) | (right; linarith))

lemma parity_and_values_of_mem_allTypes {y : Fin 4 → ℝ} (hy : y ∈ allTypes) :
    ((ThreeMulOddInt (1 / 2 - y 0) ∧ ThreeMulIsEvenInt (y 2) ∧ ThreeMulIsEvenInt (y 3) ∧ ThreeMulOddInt (1 / 2 - (-y 0 + 2 * y 1)) ∧
        ThreeMulOddInt (1 / 2 - (-y 0 - 2 * y 1))) ∨
      (ThreeMulIsEvenInt (1 / 2 - y 0) ∧ ThreeMulOddInt (y 2) ∧ ThreeMulOddInt (y 3) ∧ ThreeMulIsEvenInt (1 / 2 - (-y 0 + 2 * y 1)) ∧
        ThreeMulIsEvenInt (1 / 2 - (-y 0 - 2 * y 1)))) ∧
    (y 0 = 1 / 6 ∨ y 0 = -1 / 6 ∨ y 0 = 1 / 2 ∨ y 0 = -1 / 2) ∧
    (y 1 = 1 / 6 ∨ y 1 = -1 / 2 ∨ y 1 = -1 / 6 ∨ y 1 = 1 / 2) := by
  obtain ⟨h | h, h1⟩ := hy
  · obtain ⟨h0, k, l, hk, hl⟩ := h
    refine ⟨Or.inl ⟨?_, ⟨k, by rw [hk]; ring⟩, ⟨l, by rw [hl]; ring⟩, ?_, ?_⟩, ?_, h1⟩ <;>
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 | h1 | h1 <;> simp only [ThreeMulOddInt, ThreeMulIsEvenInt, h0, h1] <;>
      first
      | (norm_num; done)
      | (refine ⟨-2, ?_⟩; norm_num; done) | (refine ⟨-1, ?_⟩; norm_num; done)
      | (refine ⟨0, ?_⟩; norm_num; done) | (refine ⟨1, ?_⟩; norm_num; done)
      | (refine ⟨2, ?_⟩; norm_num; done) | (refine ⟨3, ?_⟩; norm_num; done)
  · obtain ⟨h0, k, l, hk, hl⟩ := h
    refine ⟨Or.inr ⟨?_, ⟨k, by rw [hk]; ring⟩, ⟨l, by rw [hl]; ring⟩, ?_, ?_⟩, ?_, h1⟩ <;>
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 | h1 | h1 <;> simp only [ThreeMulOddInt, ThreeMulIsEvenInt, h0, h1] <;>
      first
      | (norm_num; done)
      | (refine ⟨-2, ?_⟩; norm_num; done) | (refine ⟨-1, ?_⟩; norm_num; done)
      | (refine ⟨0, ?_⟩; norm_num; done) | (refine ⟨1, ?_⟩; norm_num; done)
      | (refine ⟨2, ?_⟩; norm_num; done) | (refine ⟨3, ?_⟩; norm_num; done)

lemma admissibleExponentsAt_zero_of_mem_allTypes {y : Fin 4 → ℝ} (hy : y ∈ allTypes) : AdmissibleExponentsAt 0 y := by
  obtain ⟨hd, h0, h1⟩ := parity_and_values_of_mem_allTypes hy
  have hk : coneExponent 0 / 2 = 1 / 3 := by norm_num [coneExponent]
  refine ⟨by norm_num, fun n s hs => ?_, fun i hi n => ?_⟩
  · rw [hk]
    rcases hd with ⟨a, b, c, d, e⟩ | ⟨a, b, c, d, e⟩
    · exact ⟨one_third_le_abs_half_sub_add_two_mul_int_of_parity _ _ _ _ hs (Or.inl ⟨a, b⟩), one_third_le_abs_half_sub_add_two_mul_int_of_parity _ _ _ _ hs (Or.inl ⟨a, c⟩),
        one_third_le_abs_half_sub_add_two_mul_int_of_parity _ _ _ _ hs (Or.inl ⟨d, b⟩), one_third_le_abs_half_sub_add_two_mul_int_of_parity _ _ _ _ hs (Or.inl ⟨e, b⟩)⟩
    · exact ⟨one_third_le_abs_half_sub_add_two_mul_int_of_parity _ _ _ _ hs (Or.inr ⟨a, b⟩), one_third_le_abs_half_sub_add_two_mul_int_of_parity _ _ _ _ hs (Or.inr ⟨a, c⟩),
        one_third_le_abs_half_sub_add_two_mul_int_of_parity _ _ _ _ hs (Or.inr ⟨d, b⟩), one_third_le_abs_half_sub_add_two_mul_int_of_parity _ _ _ _ hs (Or.inr ⟨e, b⟩)⟩
  · apply two_mul_eq_odd_or_half_le_abs_sub_odd
    rcases hi with rfl | rfl
    · exact h0
    · rcases h1 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))

lemma values_of_sin_three_mul_pi_mul_sub_pi_div_two_eq_zero {t : ℝ} (ht : |t| ≤ 1 / 2) (h : Real.sin (3 * (Real.pi * t - Real.pi / 2)) = 0) :
    t = -1 / 2 ∨ t = -1 / 6 ∨ t = 1 / 6 ∨ t = 1 / 2 := by
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  have hpi := Real.pi_pos
  have e : (n : ℝ) = 3 * t - 3 / 2 := by
    have : ((n : ℝ) - (3 * t - 3 / 2)) * Real.pi = 0 := by linear_combination hn
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  have lo : -3 ≤ n := by
    have : (-3 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hi : n ≤ 0 := by
    have : (n : ℝ) ≤ 0 := by linarith
    exact_mod_cast this
  interval_cases n <;> push_cast at e <;>
    first
    | (left; linarith) | (right; left; linarith) | (right; right; left; linarith)
    | (right; right; right; linarith)

lemma quaternionExpJ_three_mul_eq_ofReal_iff {t : ℝ} (ht : |t| ≤ 1 / 2) (e : ℝ) : quaternionExpJ (3 * (Real.pi * t - Real.pi / 2)) = (e : ℍ) ↔
    (t = -1 / 2 ∧ e = -1) ∨ (t = -1 / 6 ∧ e = 1) ∨ (t = 1 / 6 ∧ e = -1) ∨ (t = 1 / 2 ∧ e = 1) := by
  have hq₁ : quaternionExpJ (3 * (Real.pi * (-1 / 2) - Real.pi / 2)) = ((-1 : ℝ) : ℍ) := by
    rw [show 3 * (Real.pi * (-1 / 2) - Real.pi / 2) = -Real.pi - 2 * Real.pi by ring]
    ext <;> simp [quaternionExpJ, Real.cos_sub_two_pi, Real.sin_sub_two_pi]
  have hq₂ : quaternionExpJ (3 * (Real.pi * (-1 / 6) - Real.pi / 2)) = ((1 : ℝ) : ℍ) := by
    rw [show 3 * (Real.pi * (-1 / 6) - Real.pi / 2) = -(2 * Real.pi) by ring]
    ext <;> simp [quaternionExpJ]
  have hexp_neg_one : quaternionExpJ (3 * (Real.pi * (1 / 6) - Real.pi / 2)) = ((-1 : ℝ) : ℍ) := by
    rw [show 3 * (Real.pi * (1 / 6) - Real.pi / 2) = -Real.pi by ring]
    ext <;> simp [quaternionExpJ]
  have hq₄ : quaternionExpJ (3 * (Real.pi * (1 / 2) - Real.pi / 2)) = ((1 : ℝ) : ℍ) := by
    rw [show 3 * (Real.pi * (1 / 2) - Real.pi / 2) = 0 by ring]
    ext <;> simp [quaternionExpJ]
  have inj : ∀ a b : ℝ, (a : ℍ) = (b : ℍ) → a = b := fun a b h => by
    simpa using congrArg (fun p : ℍ => p.re) h
  constructor
  · intro h
    have hs : Real.sin (3 * (Real.pi * t - Real.pi / 2)) = 0 := by
      simpa [quaternionExpJ] using congrArg (fun p : ℍ => p.imJ) h
    rcases values_of_sin_three_mul_pi_mul_sub_pi_div_two_eq_zero ht hs with rfl | rfl | rfl | rfl
    · rw [hq₁] at h; exact Or.inl ⟨rfl, (inj _ _ h).symm⟩
    · rw [hq₂] at h; exact Or.inr (Or.inl ⟨rfl, (inj _ _ h).symm⟩)
    · rw [hexp_neg_one] at h; exact Or.inr (Or.inr (Or.inl ⟨rfl, (inj _ _ h).symm⟩))
    · rw [hq₄] at h; exact Or.inr (Or.inr (Or.inr ⟨rfl, (inj _ _ h).symm⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hq₁
    · exact hq₂
    · exact hexp_neg_one
    · exact hq₄

lemma cexp_three_mul_pi_mul_I_eq_one_iff (t : ℝ) : Complex.exp (3 * (Real.pi * t * Complex.I)) = 1 ↔ ∃ k : ℤ, t = 2 * k / 3 := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have := congrArg Complex.im hn
    simp at this
    refine ⟨n, ?_⟩
    have hpi := Real.pi_pos
    have h2 : (3 * t - 2 * n) * Real.pi = 0 := by
      linear_combination this
    rcases mul_eq_zero.1 h2 with h | h
    · linarith
    · linarith
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

lemma cexp_three_mul_pi_mul_I_eq_neg_one_iff (t : ℝ) : Complex.exp (3 * (Real.pi * t * Complex.I)) = -1 ↔
    ∃ k : ℤ, t = 1 / 3 + 2 * k / 3 := by
  have e : Complex.exp (3 * (Real.pi * t * Complex.I)) =
      -Complex.exp (3 * (Real.pi * ((t - 1 / 3 : ℝ) : ℂ) * Complex.I)) := by
    rw [show (3 * (Real.pi * t * Complex.I) : ℂ) =
      3 * (Real.pi * ((t - 1 / 3 : ℝ) : ℂ) * Complex.I) + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  rw [e, neg_eq_iff_eq_neg, neg_neg, cexp_three_mul_pi_mul_I_eq_one_iff]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith⟩

end IsotropyCubeCriterion
end MonopoleEquations
