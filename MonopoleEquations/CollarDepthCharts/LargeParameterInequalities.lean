import MonopoleEquations.CollarDepthCharts.CollarGeometryConditions
open Filter
noncomputable section
namespace MonopoleEquations.GeometricChartDepth

def LargeParameterInequalities (A κ CB C₁ L : ℝ) : Prop :=
  1 < L ∧ 1 ≤ κ * √L ∧ 1000 * A ≤ L ∧ A + CB + 1 ≤ κ * √L ∧ 2 * L ^ (1 / 20 : ℝ) ≤ 7 / 5 * L ^ (1 / 16 : ℝ) ∧
  2 * L ^ (1 / 20 : ℝ) ≤ L / 10 ^ 7 ∧ L / 10 + C₁ + L / 4 + L / 1000 ≤ L ∧
  2 * L ^ (1 / 5 : ℝ) < 9 / 10 * L - L / 4 ∧ L ^ (7 / 2 : ℝ) < 9 / 20 * (2 * L) * L ^ 3 - L / 4

theorem eventually_le_mul_sqrt {κ : ℝ} (hκ : 0 < κ) (M : ℝ) : ∀ᶠ L in atTop, M ≤ κ * √L := by
  filter_upwards [eventually_ge_atTop ((max M 0 / κ) ^ 2)] with L hL
  have h1 : |max M 0 / κ| ≤ √L := Real.abs_le_sqrt hL
  have h2 : max M 0 / κ ≤ √L := (le_abs_self _).trans h1
  have h3 : max M 0 = κ * (max M 0 / κ) := by field_simp
  calc M ≤ max M 0 := le_max_left _ _
    _ = κ * (max M 0 / κ) := h3
    _ ≤ κ * √L := mul_le_mul_of_nonneg_left h2 hκ.le

theorem eventually_le_rpow {r : ℝ} (hr : 0 < r) (M : ℝ) : ∀ᶠ L in atTop, M ≤ L ^ r :=
  (tendsto_rpow_atTop hr).eventually_ge_atTop M

theorem rpow_eq_rpow_mul_rpow_of_add_eq {L : ℝ} (hL : 0 < L) (a b c : ℝ) (h : a + b = c) : L ^ c = L ^ a * L ^ b := by
  rw [← h, Real.rpow_add hL]

theorem eventually_largeParameterInequalities (A κ CB C₁ : ℝ) (hκ : 0 < κ) : ∀ᶠ L in atTop, LargeParameterInequalities A κ CB C₁ L := by
  filter_upwards [eventually_gt_atTop 1, eventually_le_mul_sqrt hκ 1, eventually_ge_atTop (1000 * A), eventually_le_mul_sqrt hκ (A + CB + 1),
    eventually_le_rpow (r := 1 / 80) (by norm_num) (10 / 7), eventually_le_rpow (r := 19 / 20) (by norm_num) (2 * 10 ^ 7),
    eventually_ge_atTop (100 * |C₁|), eventually_le_rpow (r := 4 / 5) (by norm_num) 4,
    eventually_le_rpow (r := 1 / 2) (by norm_num) 2] with L h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hL : 0 < L := by linarith
  refine ⟨h1, h2, h3, h4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [rpow_eq_rpow_mul_rpow_of_add_eq hL (1 / 20) (1 / 80) (1 / 16) (by norm_num)]
    have := Real.rpow_nonneg hL.le (1 / 20 : ℝ)
    nlinarith
  · have e : L = L ^ (1 / 20 : ℝ) * L ^ (19 / 20 : ℝ) := by
      rw [← rpow_eq_rpow_mul_rpow_of_add_eq hL (1 / 20) (19 / 20) 1 (by norm_num), Real.rpow_one]
    have := Real.rpow_nonneg hL.le (1 / 20 : ℝ)
    have e2 : L / 10 ^ 7 = L ^ (1 / 20 : ℝ) * L ^ (19 / 20 : ℝ) / 10 ^ 7 := by rw [← e]
    rw [e2]; nlinarith
  · have := le_abs_self C₁
    linarith
  · have e : L = L ^ (1 / 5 : ℝ) * L ^ (4 / 5 : ℝ) := by
      rw [← rpow_eq_rpow_mul_rpow_of_add_eq hL (1 / 5) (4 / 5) 1 (by norm_num), Real.rpow_one]
    have := Real.rpow_pos_of_pos hL (1 / 5 : ℝ)
    have e2 : 9 / 10 * L - L / 4 = 13 / 20 * (L ^ (1 / 5 : ℝ) * L ^ (4 / 5 : ℝ)) := by rw [← e]; ring
    rw [e2]; nlinarith
  · have e : L ^ 4 = L ^ (7 / 2 : ℝ) * L ^ (1 / 2 : ℝ) := by
      rw [← rpow_eq_rpow_mul_rpow_of_add_eq hL (7 / 2) (1 / 2) 4 (by norm_num)]; norm_cast
    have hp := Real.rpow_pos_of_pos hL (7 / 2 : ℝ)
    have hL4 : L ≤ L ^ 4 := le_self_pow₀ h1.le (by norm_num)
    have e2 : 9 / 20 * (2 * L) * L ^ 3 = 9 / 10 * L ^ 4 := by ring
    rw [e2]; nlinarith

end MonopoleEquations.GeometricChartDepth
