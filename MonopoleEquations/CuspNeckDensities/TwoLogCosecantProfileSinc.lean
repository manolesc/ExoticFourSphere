import MonopoleEquations.CuspNeckDensities.TraceSecondDerivAndProfileHypotheses
open scoped ContDiff Topology Real
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace LogCosecantProfile
open MonopoleEquations.SurfaceDegenerationHypotheses

theorem analyticAt_sinc (x : ℝ) : AnalyticAt ℝ Real.sinc x := by
  rw [Real.sinc_eq_dslope]
  rcases eq_or_ne x 0 with rfl | hx
  · obtain ⟨p, hp⟩ := (Real.analyticAt_sin (x := 0))
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · have h1 : AnalyticAt ℝ (fun y => (Real.sin y - Real.sin 0) / (y - 0)) x :=
      (Real.analyticAt_sin.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
        (by simpa using hx)
    refine h1.congr ?_
    filter_upwards [dslope_eventuallyEq_slope_of_ne Real.sin hx] with y hy
    rw [hy, slope_def_field]

theorem contDiff_sinc : ContDiff ℝ ∞ Real.sinc :=
  AnalyticOnNhd.contDiff fun x _ => analyticAt_sinc x

theorem sinc_pos (x : ℝ) (h0 : -π < x) (h1 : x < π) : 0 < Real.sinc x := by
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · rw [← Real.sinc_neg, Real.sinc_of_ne_zero (by linarith)]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) (by linarith)
  · rw [Real.sinc_zero]; norm_num
  · rw [Real.sinc_of_ne_zero hp.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp h1) hp

theorem cos_le_sinc (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ π / 2) : Real.cos x ≤ Real.sinc x := by
  rcases h0.eq_or_lt with rfl | hx
  · simp
  rcases h1.lt_or_eq with h1 | rfl
  · have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
    have ht := Real.le_tan hx.le h1
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
    rw [Real.sinc_of_ne_zero hx.ne', le_div_iff₀ hx]
    linarith
  · rw [Real.cos_pi_div_two]
    exact (sinc_pos _ (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).le

theorem one_third_le_sinc (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 2 * π / 3) : 1 / 3 ≤ Real.sinc x := by
  rcases h0.eq_or_lt with rfl | hx
  · norm_num
  rw [Real.sinc_of_ne_zero hx.ne', le_div_iff₀ hx]
  have hpi := Real.pi_lt_d2
  have hpi0 := Real.pi_pos
  rcases le_total x (π / 2) with h2 | h2
  · have := Real.mul_le_sin hx.le h2
    have h4 : 1 / 3 * x ≤ 2 / π * x := by
      apply mul_le_mul_of_nonneg_right _ hx.le
      rw [le_div_iff₀ hpi0]; linarith
    linarith
  · have hs : Real.sin (π / 3) ≤ Real.sin (π - x) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_pi_sub, Real.sin_pi_div_three] at hs
    have h3 : (1.7 : ℝ) ≤ √3 := by
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
      nlinarith [Real.sqrt_nonneg 3]
    linarith

def scaledSinc (c a : ℝ) : ℝ := a * Real.sinc (c * a)

theorem mul_scaledSinc (c a : ℝ) : c * scaledSinc c a = Real.sin (c * a) := by
  unfold scaledSinc
  rcases eq_or_ne (c * a) 0 with h | h
  · rw [h, Real.sin_zero]
    rcases mul_eq_zero.1 h with h | h <;> simp [h]
  · have hc : c ≠ 0 := left_ne_zero_of_mul h
    have ha : a ≠ 0 := right_ne_zero_of_mul h
    rw [Real.sinc_of_ne_zero h]
    field_simp

theorem hasDerivAt_scaledSinc (c a : ℝ) : HasDerivAt (scaledSinc c) (Real.cos (c * a)) a := by
  rcases eq_or_ne c 0 with rfl | hc
  · have : scaledSinc 0 = fun a => a := by funext a; simp [scaledSinc]
    rw [this]; simpa using hasDerivAt_id' a
  · have : scaledSinc c = fun a => Real.sin (c * a) / c := by
      funext a; rw [← mul_scaledSinc]; field_simp
    rw [this]
    have h1 : HasDerivAt (fun x => c * x) c a := by simpa using (hasDerivAt_id a).const_mul c
    have h2 := h1.sin.div_const c
    rw [show Real.cos (c * a) = Real.cos (c * a) * c / c by field_simp]
    exact h2

def positiveSincSet (c : ℝ) : Set ℝ := {x | 0 < x ∧ 0 < Real.sinc (c * x)}

theorem isOpen_positiveSincSet (c : ℝ) : IsOpen (positiveSincSet c) :=
  (isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt continuous_const (contDiff_sinc.continuous.comp (continuous_const.mul continuous_id)))

theorem scaledSinc_pos {c x : ℝ} (h : x ∈ positiveSincSet c) : 0 < scaledSinc c x := mul_pos h.1 h.2

theorem twoLogCosecantProfile_eq_neg_two_mul_log_scaledSinc {τ x : ℝ} (h : x ∈ positiveSincSet (π * τ)) : twoLogCosecantProfile τ x = -2 * Real.log (scaledSinc (π * τ) x) := by
  unfold twoLogCosecantProfile scaledSinc
  rw [Real.log_mul h.1.ne' h.2.ne']
  ring

theorem mem_positiveSincSet {τ a : ℝ} (hτ : 0 ≤ τ) (ha : 0 < a) (h : τ * a < 1) : a ∈ positiveSincSet (π * τ) :=
  by
    have hp := Real.pi_pos
    have e : π * τ * a = π * (τ * a) := by ring
    have h0 : 0 ≤ π * (τ * a) := mul_nonneg hp.le (mul_nonneg hτ ha.le)
    have h1 : π * (τ * a) < π * 1 := mul_lt_mul_of_pos_left h hp
    exact ⟨ha, sinc_pos _ (by rw [e]; linarith) (by rw [e]; linarith)⟩

theorem deriv_twoLogCosecantProfile {τ x : ℝ} (h : x ∈ positiveSincSet (π * τ)) :
    deriv (twoLogCosecantProfile τ) x = -2 * (Real.cos (π * τ * x) / scaledSinc (π * τ) x) := by
  have he : twoLogCosecantProfile τ =ᶠ[𝓝 x] fun y => -2 * Real.log (scaledSinc (π * τ) y) := by
    filter_upwards [(isOpen_positiveSincSet _).mem_nhds h] with y hy
    exact twoLogCosecantProfile_eq_neg_two_mul_log_scaledSinc hy
  rw [he.deriv_eq]
  exact (((hasDerivAt_scaledSinc _ x).log (scaledSinc_pos h).ne').const_mul (-2)).deriv

theorem deriv_deriv_twoLogCosecantProfile {τ a : ℝ} (h : a ∈ positiveSincSet (π * τ)) :
    deriv (deriv (twoLogCosecantProfile τ)) a = 2 / scaledSinc (π * τ) a ^ 2 := by
  have he : deriv (twoLogCosecantProfile τ) =ᶠ[𝓝 a] fun y => -2 * (Real.cos (π * τ * y) / scaledSinc (π * τ) y) := by
    filter_upwards [(isOpen_positiveSincSet _).mem_nhds h] with y hy
    exact deriv_twoLogCosecantProfile hy
  rw [he.deriv_eq]
  have h1 : HasDerivAt (fun x => π * τ * x) (π * τ) a := by
    simpa using (hasDerivAt_id a).const_mul (π * τ)
  have h2 := ((h1.cos.div (hasDerivAt_scaledSinc _ a) (scaledSinc_pos h).ne').const_mul (-2))
  have h3 : HasDerivAt (fun y => -2 * (Real.cos (π * τ * y) / scaledSinc (π * τ) y)) _ a := h2
  rw [h3.deriv]
  have hS := (scaledSinc_pos h).ne'
  have hcs := mul_scaledSinc (π * τ) a
  have hsc := Real.sin_sq_add_cos_sq (π * τ * a)
  field_simp
  rw [← hsc, ← hcs]
  ring

theorem exp_twoLogCosecantProfile {τ a : ℝ} (h : a ∈ positiveSincSet (π * τ)) : Real.exp (twoLogCosecantProfile τ a) = (scaledSinc (π * τ) a ^ 2)⁻¹ := by
  rw [twoLogCosecantProfile_eq_neg_two_mul_log_scaledSinc h, show -2 * Real.log (scaledSinc (π * τ) a) = ((2 : ℕ) : ℝ) * (-Real.log (scaledSinc (π * τ) a)) by
    push_cast; ring, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (scaledSinc_pos h), inv_pow]

end LogCosecantProfile
end MonopoleEquations
