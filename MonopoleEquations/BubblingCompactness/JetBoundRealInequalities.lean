import MonopoleEquations.BubblingCompactness.JetNormBasic
open scoped ContDiff
open Metric Set
noncomputable section
namespace MonopoleEquations
namespace JetBoundInduction

theorem inv_mul_sub_eq_inv_mul_sub_mul {m J B : ℝ} (hm : 0 < m) : m⁻¹ * J - B = m⁻¹ * (J - B * m) := by
  field_simp

theorem inv_mul_sub_le_inv_mul_of_le {m J1 Lf Cf Q X B : ℝ} (hm : 0 < m) (hL : (2 - 1) * J1 - Cf * Q ≤ Lf)
    (hQ : Q ≤ X * m) (hCf : 0 ≤ Cf) (hB : Cf * X ≤ B) : m⁻¹ * J1 - B ≤ m⁻¹ * Lf := by
  have h1 : Cf * Q ≤ Cf * (X * m) := mul_le_mul_of_nonneg_left hQ hCf
  have h2 : Cf * X * m ≤ B * m := mul_le_mul_of_nonneg_right hB hm.le
  have h3 : Cf * (X * m) = Cf * X * m := by ring
  have key : J1 - B * m ≤ Lf := by linarith
  rw [inv_mul_sub_eq_inv_mul_sub_mul hm]
  exact mul_le_mul_of_nonneg_left key (inv_nonneg.2 hm.le)

theorem inv_mul_sub_mul_le_inv_mul_of_le {m J2 Lg Cg Q X B u : ℝ} (hm : 0 < m) (hL : (2 - 1) * J2 - Cg * Q ≤ Lg)
    (hQ : Q ≤ X * m + m * u) (hu : 1 ≤ u) (hCg : 0 ≤ Cg) (hX : 0 ≤ X) (hB : Cg * (X + 1) ≤ B) :
    m⁻¹ * J2 - B * u ≤ m⁻¹ * Lg := by
  have h2 : X + u ≤ (X + 1) * u := by nlinarith
  have h34 : Cg * (X + u) ≤ B * u :=
    calc Cg * (X + u) ≤ Cg * ((X + 1) * u) := mul_le_mul_of_nonneg_left h2 hCg
      _ = Cg * (X + 1) * u := by ring
      _ ≤ B * u := mul_le_mul_of_nonneg_right hB (by linarith)
  have h6 : Cg * Q ≤ B * u * m :=
    calc Cg * Q ≤ Cg * (X * m + m * u) := mul_le_mul_of_nonneg_left hQ hCg
      _ = Cg * (X + u) * m := by ring
      _ ≤ B * u * m := mul_le_mul_of_nonneg_right h34 hm.le
  have key : J2 - B * u * m ≤ Lg := by linarith
  rw [inv_mul_sub_eq_inv_mul_sub_mul hm]
  exact mul_le_mul_of_nonneg_left key (inv_nonneg.2 hm.le)

theorem inv_sq_mul_le_four_mul_inv_mul_of_le {m G a b : ℝ} (h : G ≤ 4 * a * b) :
    m⁻¹ ^ 2 * G ≤ 4 * (m⁻¹ * a) * (m⁻¹ * b) :=
  calc m⁻¹ ^ 2 * G ≤ m⁻¹ ^ 2 * (4 * a * b) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

theorem pow_le_mul_one_add_mul_sqrt_of_pow_eq {m g σ : ℝ} (n : ℕ) (hm : 0 < m) (hm1 : m ≤ 1) (hg : 0 ≤ g) (hσ : 0 ≤ σ)
    (h : σ ^ (2 * n + 6) = m * g) : σ ^ (2 * n + 8) ≤ m * (1 + g * √g) := by
  have hw0 : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hwn : (σ ^ 2) ^ (n + 3) = m * g := by
    rw [← pow_mul, show 2 * (n + 3) = 2 * n + 6 by ring]; exact h
  have h8 : σ ^ (2 * n + 8) = m * (g * σ ^ 2) := by
    rw [show 2 * n + 8 = (2 * n + 6) + 2 by ring, pow_add, h]; ring
  have hwg : (σ ^ 2) ^ (n + 3) ≤ g := by rw [hwn]; nlinarith
  have hsq := Real.sqrt_nonneg g
  have key : g * σ ^ 2 ≤ 1 + g * √g := by
    rcases le_total (σ ^ 2) 1 with h1 | h1
    · rcases le_total g 1 with h2 | h2
      · nlinarith
      · have : 1 ≤ √g := by
          have := Real.sqrt_le_sqrt h2
          rwa [Real.sqrt_one] at this
        nlinarith
    · have hw2 : (σ ^ 2) ^ 2 ≤ g := (pow_le_pow_right₀ h1 (by omega : 2 ≤ n + 3)).trans hwg
      have : σ ^ 2 ≤ √g := by
        have := Real.sqrt_le_sqrt hw2
        rwa [Real.sqrt_sq hw0] at this
      nlinarith
  rw [h8]
  exact mul_le_mul_of_nonneg_left key hm.le

theorem mul_pow_le_mul_pow_of_one_le {C s : ℝ} (n j : ℕ) (hC : 1 ≤ C) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hn : n ≤ j) :
    C * s ^ (2 * j + 4) ≤ (C * s) ^ (2 * n + 4) := by
  rw [mul_pow]
  have h1 : C ≤ C ^ (2 * n + 4) := le_self_pow₀ hC (by omega)
  have h2 : s ^ (2 * j + 4) ≤ s ^ (2 * n + 4) := pow_le_pow_of_le_one hs0 hs1 (by omega)
  exact mul_le_mul h1 h2 (pow_nonneg hs0 _) (pow_nonneg (by linarith) _)

theorem mul_pow_le_pow_mul_pow_of_le {C s : ℝ} (j n : ℕ) (hC : 0 ≤ C) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hn : 2 * j + 4 ≤ n) :
    (C * s) ^ n ≤ C ^ n * s ^ (2 * j + 4) := by
  rw [mul_pow]; exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hs0 hs1 hn) (pow_nonneg hC _)

end JetBoundInduction
end MonopoleEquations
