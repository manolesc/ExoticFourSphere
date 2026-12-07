import MonopoleEquations.ControlledCharts.LogWeightDerivativeBounds

namespace MonopoleEquations.ScaledChartPotentialBounds

theorem sq_div_sq_add_mul_div_le_div_four (a μ CG Cd : ℝ) (hμ : 0 < μ) (ha1 : 1 ≤ a) (hCG : 0 ≤ CG) (hCd : 0 ≤ Cd)
    (h1 : 40 * (CG + 1) ^ 2 / μ ≤ a) (h2 : 24 * (Cd + 1) * (CG + 1) / μ ≤ a) :
    5 * CG ^ 2 / a ^ 2 + 3 * Cd * CG / a ≤ μ / 4 := by
  rw [div_le_iff₀ hμ] at h1 h2
  have ha0 : 0 < a := by linarith
  have e1 : 5 * CG ^ 2 / a ^ 2 ≤ μ / 8 := by
    rw [div_le_iff₀ (by positivity)]
    have : a ≤ a ^ 2 := by nlinarith
    have : a * μ ≤ a ^ 2 * μ := mul_le_mul_of_nonneg_right this hμ.le
    nlinarith
  have e2 : 3 * Cd * CG / a ≤ μ / 8 := by
    rw [div_le_iff₀ ha0]
    nlinarith [mul_nonneg hCd hCG]
  linarith

theorem mul_le_div_four_of_le (t t0 μ X : ℝ) (hμ : 0 < μ) (hX : 0 ≤ X) (ht : 0 ≤ t) (ht0 : t ≤ t0)
    (h : t0 ≤ μ / (4 * (X + 1))) : t * X ≤ μ / 4 := by
  have h1 : t ≤ μ / (4 * (X + 1)) := ht0.trans h
  rw [le_div_iff₀ (by positivity)] at h1
  nlinarith

theorem mul_div_le_one_div_of_le (β β0 Mlb A : ℝ) (hA : 1 ≤ A) (hM : 0 ≤ Mlb) (hβ : 0 < β) (hβ0 : β ≤ β0)
    (h : β0 ≤ A / (2 * 10 ^ 5 * (Mlb + 1))) : β * Mlb / A ≤ 1 / (2 * 10 ^ 5) := by
  have h1 : β ≤ A / (2 * 10 ^ 5 * (Mlb + 1)) := hβ0.trans h
  rw [le_div_iff₀ (by positivity)] at h1
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

end MonopoleEquations.ScaledChartPotentialBounds
