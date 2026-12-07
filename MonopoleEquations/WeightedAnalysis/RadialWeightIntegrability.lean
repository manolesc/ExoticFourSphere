import MonopoleEquations.WeightedAnalysis.SlowWeightGradient
open scoped Topology ContDiff
open Filter Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace PuncturedPlaneRadialProfiles
open WeightedPuncturedPlane

def radialProfile (y : ℝ) : ℝ :=
  (√(1 + y ^ 2) - Real.smoothTransition (2 - 2 * y) * Real.log y) ^ (-4 : ℝ) /
    Real.exp (Real.smoothTransition (2 - 2 * y) * Real.log y) ^ 2

theorem rpow_div_sq_eq_radialProfile_norm : (fun z : ℂ => slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2) = fun z => radialProfile ‖z‖ := rfl

theorem radialProfile_eq_of_nonneg {y : ℝ} (hy : 0 ≤ y) : radialProfile y = slowWeight (y : ℂ) ^ (-4 : ℝ) / lengthScale (y : ℂ) ^ 2 := by
  simp only [radialProfile, slowWeight, lengthScale, diskCutoff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]

theorem rpow_neg_four_eq_inv_pow {x : ℝ} (hx : 0 < x) : x ^ (-4 : ℝ) = (x ^ 4)⁻¹ := by
  rw [Real.rpow_neg hx.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem radialProfile_nonneg {y : ℝ} (hy : 0 ≤ y) : 0 ≤ radialProfile y := by
  rw [radialProfile_eq_of_nonneg hy, rpow_neg_four_eq_inv_pow (slowWeight_pos _)]; have := lengthScale_pos (y : ℂ); positivity

theorem mul_radialProfile_le_of_le_half {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1 / 2) :
    y * radialProfile y ≤ ((1 - Real.log y) ^ 4)⁻¹ / y := by
  have hz : ‖(y : ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  have hz0 : (y : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [radialProfile_eq_of_nonneg h0.le, lengthScale_eq_norm_of_norm_le (by rw [hz]; exact h1) hz0, hz, rpow_neg_four_eq_inv_pow (slowWeight_pos _)]
  have hr := one_sub_log_norm_le_slowWeight (z := (y : ℂ)) (by rw [hz]; exact h1)
  rw [hz] at hr
  have hl : Real.log y < 0 := Real.log_neg h0 (by linarith)
  have hp : 0 < 1 - Real.log y := by linarith
  have h4 : ((slowWeight (y : ℂ)) ^ 4)⁻¹ ≤ ((1 - Real.log y) ^ 4)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hp.le hr 4)
  calc y * (((slowWeight (y : ℂ)) ^ 4)⁻¹ / y ^ 2) = ((slowWeight (y : ℂ)) ^ 4)⁻¹ / y := by field_simp
    _ ≤ ((1 - Real.log y) ^ 4)⁻¹ / y := div_le_div_of_nonneg_right h4 h0.le

theorem mul_radialProfile_le_of_half_lt {y : ℝ} (h : 1 / 2 < y) : y * radialProfile y ≤ 4 * (1 + y ^ 2)⁻¹ := by
  have h0 : 0 < y := by linarith
  have hz : ‖(y : ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  have hz0 : (y : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  rw [radialProfile_eq_of_nonneg h0.le, rpow_neg_four_eq_inv_pow (slowWeight_pos _)]
  have he : 1 / 2 ≤ lengthScale (y : ℂ) := by
    have := min_norm_one_le_lengthScale_of_ne_zero hz0; rw [hz] at this
    exact le_trans (le_min h.le (by norm_num)) this
  have hr : √(1 + y ^ 2) ≤ slowWeight (y : ℂ) := by have := sqrt_one_add_norm_sq_le_slowWeight (y : ℂ); rwa [hz] at this
  have hs : (√(1 + y ^ 2)) ^ 4 = (1 + y ^ 2) ^ 2 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
  have h4 : ((slowWeight (y : ℂ)) ^ 4)⁻¹ ≤ ((1 + y ^ 2) ^ 2)⁻¹ := by
    rw [← hs]; exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (Real.sqrt_nonneg _) hr 4)
  have hel : (lengthScale (y : ℂ) ^ 2)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hq : 0 < 1 + y ^ 2 := by positivity
  calc y * (((slowWeight (y : ℂ)) ^ 4)⁻¹ / lengthScale (y : ℂ) ^ 2)
        = y * ((slowWeight (y : ℂ)) ^ 4)⁻¹ * (lengthScale (y : ℂ) ^ 2)⁻¹ := by ring
    _ ≤ y * ((1 + y ^ 2) ^ 2)⁻¹ * 4 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h4 h0.le) hel (by positivity) (by positivity)
    _ ≤ 4 * (1 + y ^ 2)⁻¹ := by
        rw [show y * ((1 + y ^ 2) ^ 2)⁻¹ * 4 = 4 * (1 + y ^ 2)⁻¹ * (y / (1 + y ^ 2)) by field_simp]
        refine mul_le_of_le_one_right (by positivity) ?_
        rw [div_le_one hq]; nlinarith

def logPowerAntiderivative (y : ℝ) : ℝ := if y ≤ 0 then 0 else 1 / 3 * ((1 - Real.log y) ^ 3)⁻¹

theorem hasDerivAt_logPowerAntiderivative {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasDerivAt logPowerAntiderivative (((1 - Real.log x) ^ 4)⁻¹ / x) x := by
  have hl : Real.log x < 0 := Real.log_neg hx hx1
  have hp : 0 < 1 - Real.log x := by linarith
  have h1 : HasDerivAt (fun y => 1 - Real.log y) (0 - x⁻¹) x :=
    (hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_log hx.ne')
  have h2 := ((h1.pow 3).inv (pow_pos hp 3).ne').const_mul (1 / 3 : ℝ)
  have e : logPowerAntiderivative =ᶠ[𝓝 x] fun y => 1 / 3 * ((1 - Real.log y) ^ 3)⁻¹ :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => by simp [logPowerAntiderivative, not_le.2 (show (0 : ℝ) < y from hy)]
  refine (h2.congr_of_eventuallyEq e).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem continuousOn_logPowerAntiderivative : ContinuousOn logPowerAntiderivative (Icc 0 (1 / 2)) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · refine ContinuousWithinAt.mono ?_ Icc_subset_Ici_self
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
    have h0 : logPowerAntiderivative 0 = 0 := by simp [logPowerAntiderivative]
    rw [h0]
    have h1 : Tendsto (fun y => 1 - Real.log y) (𝓝[>] 0) atTop := by
      have := tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
      exact (tendsto_atTop_add_const_left _ 1 this).congr fun y => by simp [sub_eq_add_neg]
    have h2 := ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 3 ≠ 0) |>.comp h1)).const_mul
      (1 / 3 : ℝ))
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [logPowerAntiderivative, not_le.2 (show (0 : ℝ) < y from hy)]
  · exact (hasDerivAt_logPowerAntiderivative hx0 (by linarith [hx.2])).continuousAt.continuousWithinAt

theorem integrableOn_inv_one_sub_log_pow_div : IntegrableOn (fun y : ℝ => ((1 - Real.log y) ^ 4)⁻¹ / y) (Ioc 0 (1 / 2)) :=
  intervalIntegral.integrableOn_deriv_of_nonneg continuousOn_logPowerAntiderivative (fun x hx => hasDerivAt_logPowerAntiderivative hx.1 (by linarith [hx.2]))
    (fun x hx => by
      have hl : Real.log x < 0 := Real.log_neg hx.1 (by linarith [hx.2])
      have : 0 < 1 - Real.log x := by linarith
      have := hx.1
      positivity)

theorem measurable_radialProfile : Measurable radialProfile := by
  unfold radialProfile
  have hs : Measurable fun y : ℝ => Real.smoothTransition (2 - 2 * y) :=
    (Real.smoothTransition.continuous.comp (by fun_prop)).measurable
  fun_prop

theorem integrable_slowWeight_rpow_div_lengthScale_sq : Integrable (fun z : ℂ => slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2) := by
  rw [rpow_div_sq_eq_radialProfile_norm, integrable_fun_norm_addHaar volume (f := radialProfile), Complex.finrank_real_complex]
  simp only [Nat.reduceSub, pow_one, smul_eq_mul]
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hm : AEStronglyMeasurable (fun y : ℝ => y * radialProfile y) volume :=
    (measurable_id.mul measurable_radialProfile).aestronglyMeasurable
  refine IntegrableOn.union ?_ ?_
  · refine integrableOn_inv_one_sub_log_pow_div.mono' hm.restrict ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun y hy => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy.1.le (radialProfile_nonneg hy.1.le))]
    exact mul_radialProfile_le_of_le_half hy.1 hy.2
  · refine (integrable_inv_one_add_sq.const_mul 4).integrableOn.mono' hm.restrict
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy => ?_))
    have hy0 : (0 : ℝ) ≤ y := by have : (1 / 2 : ℝ) < y := hy; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hy0 (radialProfile_nonneg hy0))]
    exact mul_radialProfile_le_of_half_lt hy

end PuncturedPlaneRadialProfiles
end MonopoleEquations
