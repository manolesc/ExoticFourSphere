import Mathlib

noncomputable section
namespace MonopoleEquations.PlanarIteratedPartialDerivSum

theorem sq_le_eight_mul_mul_of_forall_le (a x y : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l : ℝ, 0 < l → a ≤ 2 * l * x + l⁻¹ * y) : a ^ 2 ≤ 8 * x * y := by
  rcases ha.eq_or_lt with h0 | ha'
  · rw [← h0]; nlinarith [mul_nonneg hx hy]
  rcases hx.eq_or_lt with hx0 | hx'
  · exfalso
    have h1 := h (2 * (y + 1) / a) (by positivity)
    rw [← hx0, mul_zero, zero_add, inv_div] at h1
    have h2 : a / (2 * (y + 1)) * y ≤ a / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  · have h1 := h (a / (4 * x)) (by positivity)
    rw [inv_div] at h1
    have e : 2 * (a / (4 * x)) * x = a / 2 := by field_simp; ring
    have e2 : 4 * x / a * y = 4 * x * y / a := by ring
    rw [e, e2] at h1
    have h3 : a / 2 ≤ 4 * x * y / a := by linarith
    rw [le_div_iff₀ ha'] at h3
    nlinarith

theorem pow_le_of_sq_succ_le_eight_mul (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (h : ∀ k, a (k + 1) ^ 2 ≤ 8 * a k * a (k + 2))
    (n m : ℕ) (hnm : n ≤ m) : a n ^ m ≤ a 0 ^ (m - n) * ((8 : ℝ) ^ (m ^ 2) * a m) ^ n := by
  set y : ℕ → ℝ := fun n => (8 : ℝ) ^ (n ^ 2) * a n with hy
  have y0 : ∀ n, 0 ≤ y n := fun n => mul_nonneg (by positivity) (ha n)
  have hyy : ∀ k, y (k + 1) ^ 2 ≤ y k * y (k + 2) := by
    intro k
    simp only [y]
    have h8 : ((8 : ℝ) ^ ((k + 1) ^ 2)) ^ 2 * 8 ≤ 8 ^ (k ^ 2) * 8 ^ ((k + 2) ^ 2) := by
      rw [← pow_mul, ← pow_succ, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have := h k
    have hak := ha k; have hak2 := ha (k + 2)
    calc ((8 : ℝ) ^ ((k + 1) ^ 2) * a (k + 1)) ^ 2 = ((8 : ℝ) ^ ((k + 1) ^ 2)) ^ 2 * a (k + 1) ^ 2 := by ring
      _ ≤ ((8 : ℝ) ^ ((k + 1) ^ 2)) ^ 2 * (8 * a k * a (k + 2)) := by gcongr
      _ = (((8 : ℝ) ^ ((k + 1) ^ 2)) ^ 2 * 8) * (a k * a (k + 2)) := by ring
      _ ≤ (8 ^ (k ^ 2) * 8 ^ ((k + 2) ^ 2)) * (a k * a (k + 2)) := by gcongr
      _ = _ := by ring
  have S : ∀ k, y k ^ (k + 1) ≤ y 0 * y (k + 1) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rcases (y0 (k + 1)).eq_or_lt with hz | hp
      · rw [← hz, zero_pow (by omega)]; exact mul_nonneg (y0 0) (pow_nonneg (y0 _) _)
      · have A : y (k + 1) ^ k * y (k + 1) ^ (k + 2) ≤ y (k + 1) ^ k * (y 0 * y (k + 2) ^ (k + 1)) := by
          calc y (k + 1) ^ k * y (k + 1) ^ (k + 2) = (y (k + 1) ^ 2) ^ (k + 1) := by ring
            _ ≤ (y k * y (k + 2)) ^ (k + 1) := pow_le_pow_left₀ (pow_nonneg (y0 _) _) (hyy k) _
            _ = y k ^ (k + 1) * y (k + 2) ^ (k + 1) := by ring
            _ ≤ (y 0 * y (k + 1) ^ k) * y (k + 2) ^ (k + 1) :=
                mul_le_mul_of_nonneg_right ih (pow_nonneg (y0 _) _)
            _ = _ := by ring
        exact le_of_mul_le_mul_left A (pow_pos hp k)
  have T : ∀ m, n ≤ m → y n ^ m ≤ y 0 ^ (m - n) * y m ^ n := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rcases Nat.eq_zero_or_pos m with h0 | hmpos
      · subst h0; have : n = 0 := by omega
        subst this; simp
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
      have e1 : n + d - n = d := by omega
      have e2 : n + d + 1 - n = d + 1 := by omega
      rw [e1] at ih; rw [e2]
      refine (pow_le_pow_iff_left₀ (pow_nonneg (y0 _) _) (mul_nonneg (pow_nonneg (y0 0) _)
        (pow_nonneg (y0 _) _)) (show n + d ≠ 0 by omega)).1 ?_
      calc (y n ^ (n + d + 1)) ^ (n + d) = (y n ^ (n + d)) ^ (n + d + 1) := by ring
        _ ≤ (y 0 ^ d * y (n + d) ^ n) ^ (n + d + 1) := pow_le_pow_left₀ (pow_nonneg (y0 _) _) ih _
        _ = y 0 ^ (d * (n + d + 1)) * (y (n + d) ^ (n + d + 1)) ^ n := by ring
        _ ≤ y 0 ^ (d * (n + d + 1)) * (y 0 * y (n + d + 1) ^ (n + d)) ^ n := by
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (y0 _) _) (S (n + d)) _)
              (pow_nonneg (y0 0) _)
        _ = (y 0 ^ (d + 1) * y (n + d + 1) ^ n) ^ (n + d) := by ring
  have hT := T m hnm
  have han : a n ≤ y n := by
    simp only [y]
    have := ha n
    nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 8 by norm_num) (n := n ^ 2)]
  calc a n ^ m ≤ y n ^ m := pow_le_pow_left₀ (ha n) han m
    _ ≤ _ := hT
    _ = _ := by simp [y]

end MonopoleEquations.PlanarIteratedPartialDerivSum
