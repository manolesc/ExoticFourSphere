import MonopoleEquations.NeckMetricEstimates.LogSincSumDeriv
open scoped ContDiff Topology Real
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace SincLogProfile

theorem deriv_sincLogProfile_eq_logSinQuotientDeriv (y : ℝ) (hy : y ∈ puncturedInterval) : deriv sincLogProfile y = -2 * y⁻¹ - logSinQuotientDeriv y := by
  rw [deriv_sincLogProfile y hy.1.1 hy.1.2, deriv_logSincSum y hy]

theorem deriv_deriv_sincLogProfile_eq_logSinQuotientSecondDeriv (y : ℝ) (hy : y ∈ puncturedInterval) : deriv (deriv sincLogProfile) y = 2 * (y ^ 2)⁻¹ - logSinQuotientSecondDeriv y := by
  rw [deriv_deriv_sincLogProfile y hy.1.1 hy.1.2, deriv_deriv_logSincSum y hy]

theorem sin_pi_mul_one_sub (y : ℝ) : Real.sin (π * (1 - y)) = Real.sin (π * y) := by
  rw [mul_sub, mul_one, Real.sin_pi_sub]

theorem cos_pi_mul_one_sub (y : ℝ) : Real.cos (π * (1 - y)) = -Real.cos (π * y) := by
  rw [mul_sub, mul_one, Real.cos_pi_sub]

theorem deriv_sincLogProfile_le_of_lt_one (y : ℝ) (h0 : 0 < y) (hl : y < 1) : deriv sincLogProfile y ≤ -1 / y := by
  have hy : y ∈ puncturedInterval := ⟨⟨h0, by linarith⟩, hl.ne⟩
  have h1' : 0 < 1 - y := by linarith
  have key := mul_cos_le_sin (π * (1 - y)) (by positivity) (by nlinarith [Real.pi_pos])
  rw [sin_pi_mul_one_sub, cos_pi_mul_one_sub] at key
  have hs : 0 < Real.sin (π * y) := sin_pi_mul_pos y h0 hl
  rw [deriv_sincLogProfile_eq_logSinQuotientDeriv y hy]; unfold logSinQuotientDeriv
  set c := Real.cos (π * y)
  set s := Real.sin (π * y)
  have h2 : 0 ≤ (π * c * (1 - y) + s) / (s * (1 - y)) := div_nonneg (by nlinarith) (by positivity)
  have e : (π * c * (1 - y) + s) / (s * (1 - y)) = π * c / s + (1 - y)⁻¹ := by
    field_simp
  rw [e] at h2
  have : -1 / y = -y⁻¹ := by ring
  linarith

theorem deriv_sincLogProfile_le (y : ℝ) (h0 : 0 < y) (h1 : y ≤ 1) : deriv sincLogProfile y ≤ -1 / y := by
  rcases eq_or_lt_of_le h1 with rfl | hl
  · exact le_at_one_of_continuousAt_of_le (f := deriv sincLogProfile) (g := fun y => -1 / y)
      (contDiffOn_deriv_sincLogProfile.continuousOn.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num)))
      (continuousAt_const.div continuousAt_id (by norm_num))
      (fun z hz => deriv_sincLogProfile_le_of_lt_one z (by linarith [hz.1]) hz.2)
  · exact deriv_sincLogProfile_le_of_lt_one y h0 hl

theorem one_div_sq_le_deriv_deriv_sincLogProfile_of_mem (y : ℝ) (hy : y ∈ puncturedInterval) : 1 / y ^ 2 ≤ deriv (deriv sincLogProfile) y := by
  have hs := sin_pi_mul_ne_zero_of_mem y hy
  have h1' : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy.2)
  have key := Real.sin_sq_le_sq (x := π * (1 - y))
  rw [sin_pi_mul_one_sub] at key
  rw [deriv_deriv_sincLogProfile_eq_logSinQuotientSecondDeriv y hy]; unfold logSinQuotientSecondDeriv
  have hs2 : 0 < Real.sin (π * y) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hs))
  have ht2 : 0 < (1 - y) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h1'))
  have k2 : ((1 - y) ^ 2)⁻¹ ≤ π ^ 2 / Real.sin (π * y) ^ 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ ht2 hs2]; nlinarith
  have := neg_div (Real.sin (π * y) ^ 2) (π ^ 2)
  have : 1 / y ^ 2 = (y ^ 2)⁻¹ := one_div _
  linarith

theorem one_div_sq_le_deriv_deriv_sincLogProfile (y : ℝ) (h0 : 0 < y) (h1 : y < 2) : 1 / y ^ 2 ≤ deriv (deriv sincLogProfile) y := by
  rcases eq_or_ne y 1 with rfl | hne
  · exact le_at_one_of_continuousAt_of_le (f := fun y => 1 / y ^ 2) (g := deriv (deriv sincLogProfile))
      (continuousAt_const.div (continuousAt_id.pow 2) (by norm_num))
      (contDiffOn_deriv_deriv_sincLogProfile.continuousOn.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num)))
      (fun z hz => one_div_sq_le_deriv_deriv_sincLogProfile_of_mem z ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, hz.2.ne⟩)
  · exact one_div_sq_le_deriv_deriv_sincLogProfile_of_mem y ⟨⟨h0, h1⟩, hne⟩

theorem deriv_deriv_sincLogProfile_add_one_sub (y : ℝ) (h0 : 0 < y) (h1 : y < 1) :
    deriv (deriv sincLogProfile) y + deriv (deriv sincLogProfile) (1 - y) = 2 * (π / Real.sin (π * y)) ^ 2 := by
  rw [deriv_deriv_sincLogProfile_eq_logSinQuotientSecondDeriv y ⟨⟨h0, by linarith⟩, h1.ne⟩, deriv_deriv_sincLogProfile_eq_logSinQuotientSecondDeriv (1 - y) ⟨⟨by linarith, by linarith⟩, by
    show 1 - y ≠ 1; intro h; linarith⟩]
  unfold logSinQuotientSecondDeriv
  rw [sin_pi_mul_one_sub, sub_sub_cancel]
  ring

theorem exists_bound_of_pos_of_le_three_halves : ∃ C, ∀ y, 0 < y → y ≤ 3 / 2 →
    |deriv sincLogProfile y| ≤ C / y ∧ deriv (deriv sincLogProfile) y ≤ C / y ^ 2 := by
  have hK : Icc (0 : ℝ) (3 / 2) ⊆ Ioo (-1) 2 := fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn (contDiffOn_deriv_logSincSum.continuousOn.mono hK)
  obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn (contDiffOn_deriv_deriv_logSincSum.continuousOn.mono hK)
  refine ⟨2 + 3 * max (max B1 B2) 0, fun y h0 h1 => ?_⟩
  have hy : y ∈ Icc (0 : ℝ) (3 / 2) := ⟨h0.le, h1⟩
  have e1 := hB1 y hy
  have e2 := hB2 y hy
  rw [Real.norm_eq_abs] at e1 e2
  have hB1' : |deriv logSincSum y| ≤ max (max B1 B2) 0 := e1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hB2' : |deriv (deriv logSincSum) y| ≤ max (max B1 B2) 0 :=
    e2.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hB0 : 0 ≤ max (max B1 B2) 0 := le_max_right _ _
  set B := max (max B1 B2) 0
  rw [deriv_sincLogProfile y h0 (by linarith), deriv_deriv_sincLogProfile y h0 (by linarith)]
  have hyi : y * y⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
  have hyp : 0 < y⁻¹ := inv_pos.2 h0
  have hy2 : 0 < y ^ 2 := by positivity
  have hyi2 : y ^ 2 * (y ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hy2.ne'
  constructor
  · have ha : |-2 * y⁻¹ - deriv logSincSum y| ≤ 2 * y⁻¹ + B :=
      abs_le.2 ⟨by linarith [(abs_le.1 hB1').2], by linarith [(abs_le.1 hB1').1]⟩
    rw [le_div_iff₀ h0]
    have := mul_le_mul_of_nonneg_right ha h0.le
    nlinarith
  · rw [le_div_iff₀ hy2]
    have hd := (abs_le.1 hB2').1
    have : y ^ 2 ≤ 9 / 4 := by nlinarith
    nlinarith

end SincLogProfile
end MonopoleEquations
