import MonopoleEquations.NeckMetricEstimates.OrientationReversingLoop
open scoped ENNReal Topology
open MeasureTheory Set Filter
noncomputable section
namespace MonopoleEquations
namespace LogCuspIntegral

theorem lintegral_Ici_one_div_sq (a : ℝ) (ha : 0 < a) :
    ∫⁻ t in Ici a, ENNReal.ofReal (1 / t ^ 2) = ENNReal.ofReal (1 / a) := by
  rw [← setLIntegral_congr Ioi_ae_eq_Ici]
  have hint : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi a) := integrableOn_Ioi_rpow_of_lt (by norm_num) ha
  rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun t => ENNReal.ofReal (t ^ (-2 : ℝ))) (fun t ht => by
    have ht0 : 0 < t := ha.trans ht
    simp only
    rw [Real.rpow_neg ht0.le, one_div]
    norm_cast)]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => (Real.rpow_pos_of_pos (ha.trans ht) _).le),
    integral_Ioi_rpow_of_lt (by norm_num) ha]
  congr 1
  norm_num
  rw [Real.rpow_neg_one]

theorem lintegral_Icc_one_div (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ t in Icc a b, ENNReal.ofReal (1 / t) = ENNReal.ofReal (Real.log (b / a)) := by
  have hc : ContinuousOn (fun t : ℝ => 1 / t) (Icc a b) :=
    continuousOn_const.div continuousOn_id fun t ht => (ha.trans_le ht.1).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun t ht => (one_div_pos.2 (ha.trans_le ht.1)).le),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  simp only [one_div]
  rw [integral_inv_of_pos ha (ha.trans_le hab)]

def negInvLog (ρ : ℝ) : ℝ := -1 / Real.log ρ

theorem continuousOn_negInvLog (r : ℝ) (_hr : 0 < r) (hr1 : r < 1) : ContinuousOn negInvLog (Icc 0 r) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h | h
  · subst h
    apply ContinuousAt.continuousWithinAt
    rw [← continuousWithinAt_compl_self]
    have : Tendsto (fun y => (Real.log y)⁻¹) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_inv_atBot_zero.comp Real.tendsto_log_nhdsNE_zero
    have h2 := this.const_mul (-1)
    simp only [mul_zero] at h2
    have hF : negInvLog = fun y => -(Real.log y)⁻¹ := by funext y; simp [negInvLog, div_eq_mul_inv]
    rw [ContinuousWithinAt, hF]
    simpa using h2
  · apply ContinuousAt.continuousWithinAt
    have hl : Real.log x ≠ 0 := (Real.log_neg h (hx.2.trans_lt hr1)).ne
    exact continuousAt_const.div (Real.continuousAt_log h.ne') hl

theorem hasDerivAt_negInvLog (r : ℝ) (hr1 : r < 1) : ∀ x ∈ Ioo 0 r, HasDerivAt negInvLog (1 / (x * Real.log x ^ 2)) x := by
  intro x hx
  have hl : Real.log x ≠ 0 := (Real.log_neg hx.1 (hx.2.trans hr1)).ne
  have h := ((Real.hasDerivAt_log hx.1.ne').inv hl).neg
  have hF : negInvLog = -Real.log⁻¹ := by funext y; simp [negInvLog, div_eq_mul_inv]
  have e : 1 / (x * Real.log x ^ 2) = -(-x⁻¹ / Real.log x ^ 2) := by
    rw [neg_div, neg_neg, one_div, mul_inv, div_eq_mul_inv]
  rw [hF, e]
  exact h

theorem lintegral_Ioo_one_div_mul_log_sq (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∫⁻ ρ in Ioo 0 r, ENNReal.ofReal (1 / (ρ * Real.log ρ ^ 2)) = ENNReal.ofReal (-1 / Real.log r) := by
  have hnn : ∀ x ∈ Ioo 0 r, 0 ≤ 1 / (x * Real.log x ^ 2) := fun x hx => by
    have := hx.1; positivity
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg (continuousOn_negInvLog r hr hr1) (hasDerivAt_negInvLog r hr1) hnn
  rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint, ← intervalIntegral.integral_of_le hr.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le (continuousOn_negInvLog r hr hr1) (hasDerivAt_negInvLog r hr1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2 hint)]
  · simp [negInvLog]
  · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => by have := hx.1; positivity

end LogCuspIntegral
end MonopoleEquations
