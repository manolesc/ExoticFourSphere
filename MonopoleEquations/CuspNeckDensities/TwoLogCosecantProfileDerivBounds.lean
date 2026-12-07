import MonopoleEquations.CuspNeckDensities.TwoLogCosecantProfileSinc
open scoped ContDiff Topology Real
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace LogCosecantProfile
open MonopoleEquations.SurfaceDegenerationHypotheses

theorem contDiffOn_twoLogCosecantProfile :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => twoLogCosecantProfile q.1 q.2) {q | 0 < q.2 ∧ |q.1 * q.2| < 1} := by
  unfold twoLogCosecantProfile
  have hs : ContDiff ℝ ∞ (fun q : ℝ × ℝ => Real.sinc (π * q.1 * q.2)) :=
    contDiff_sinc.comp ((contDiff_const.mul contDiff_fst).mul contDiff_snd)
  refine ((contDiffOn_const.mul (contDiff_snd.contDiffOn.log ?_)).sub
    (contDiffOn_const.mul (hs.contDiffOn.log ?_)))
  · intro q hq; exact hq.1.ne'
  · intro q hq
    have h := abs_lt.1 hq.2
    have e : π * q.1 * q.2 = π * (q.1 * q.2) := by ring
    have hp := Real.pi_pos
    exact (sinc_pos _ (by rw [e]; nlinarith) (by rw [e]; nlinarith)).ne'

theorem twoLogCosecantProfile_inv_eq_two_mul_log (A a : ℝ) (ha : 0 < a) (hA : a < A) :
    twoLogCosecantProfile A⁻¹ a = 2 * Real.log (π / A / Real.sin (π * a / A)) := by
  have hA0 : 0 < A := ha.trans hA
  have hp := Real.pi_pos
  have hx : 0 < π * a / A := by positivity
  have hx1 : π * a / A < π := by rw [div_lt_iff₀ hA0]; nlinarith
  have hsin := Real.sin_pos_of_pos_of_lt_pi hx hx1
  have h1 : Real.log (Real.sin (π * a / A) / (π * a / A)) =
      Real.log (Real.sin (π * a / A)) - Real.log (π * a / A) := Real.log_div hsin.ne' hx.ne'
  have h2 : Real.log (π * a / A) = Real.log π + Real.log a - Real.log A := by
    rw [Real.log_div (by positivity) hA0.ne', Real.log_mul hp.ne' ha.ne']
  have h3 : Real.log (π / A / Real.sin (π * a / A)) =
      Real.log π - Real.log A - Real.log (Real.sin (π * a / A)) := by
    rw [Real.log_div (by positivity) hsin.ne', Real.log_div hp.ne' hA0.ne']
  unfold twoLogCosecantProfile
  rw [show π * A⁻¹ * a = π * a / A by ring, Real.sinc_of_ne_zero hx.ne', h1, h2, h3]
  ring

theorem twoLogCosecantProfile_inv_sub (A a : ℝ) (ha : 0 < a) (hA : a < A) : twoLogCosecantProfile A⁻¹ (A - a) = twoLogCosecantProfile A⁻¹ a := by
  have hA0 : 0 < A := ha.trans hA
  rw [twoLogCosecantProfile_inv_eq_two_mul_log A (A - a) (by linarith) (by linarith), twoLogCosecantProfile_inv_eq_two_mul_log A a ha hA,
    show π * (A - a) / A = π - π * a / A by rw [mul_sub, sub_div, mul_div_cancel_right₀ _ hA0.ne'],
    Real.sin_pi_sub]

theorem deriv_twoLogCosecantProfile_bounds (τ a : ℝ) (hτ : 0 ≤ τ) (ha : 0 < a) (h : τ * a ≤ 1 / 2) :
    -2 / a ≤ deriv (twoLogCosecantProfile τ) a ∧ deriv (twoLogCosecantProfile τ) a ≤ 0 := by
  have hG := mem_positiveSincSet hτ ha (by linarith)
  rw [deriv_twoLogCosecantProfile hG]
  have hS := scaledSinc_pos hG
  have e : π * τ * a = π * (τ * a) := by ring
  have hp := Real.pi_pos
  have hx0 : 0 ≤ π * τ * a := by rw [e]; exact mul_nonneg hp.le (mul_nonneg hτ ha.le)
  have hx1 : π * τ * a ≤ π / 2 := by rw [e]; nlinarith
  have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hx1
  have hcs := cos_le_sinc _ hx0 hx1
  constructor
  · have : Real.cos (π * τ * a) / scaledSinc (π * τ) a ≤ 1 / a := by
      rw [div_le_div_iff₀ hS ha]
      unfold scaledSinc
      nlinarith [mul_le_mul_of_nonneg_left hcs ha.le]
    have e2 : -2 / a = -2 * (1 / a) := by ring
    rw [e2]; linarith
  · have := div_nonneg hc hS.le
    linarith

theorem deriv_deriv_twoLogCosecantProfile_eq_and_ge (τ a : ℝ) (hτ : 0 ≤ τ) (ha : 0 < a) (h : τ * a < 1) :
    deriv (deriv (twoLogCosecantProfile τ)) a = 2 * Real.exp (twoLogCosecantProfile τ a) ∧ 2 / a ^ 2 ≤ deriv (deriv (twoLogCosecantProfile τ)) a := by
  have hG := mem_positiveSincSet hτ ha h
  rw [deriv_deriv_twoLogCosecantProfile hG, exp_twoLogCosecantProfile hG]
  have hS := scaledSinc_pos hG
  refine ⟨by ring, ?_⟩
  have hle : scaledSinc (π * τ) a ≤ a := by
    unfold scaledSinc; nlinarith [Real.sinc_le_one (π * τ * a)]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hS.le hle 2)

theorem exp_twoLogCosecantProfile_le (τ a : ℝ) (hτ : 0 ≤ τ) (ha : 0 < a) (h : τ * a ≤ 2 / 3) :
    Real.exp (twoLogCosecantProfile τ a) ≤ 9 / a ^ 2 := by
  have hG := mem_positiveSincSet hτ ha (by linarith)
  rw [exp_twoLogCosecantProfile hG]
  have hS := scaledSinc_pos hG
  have e : π * τ * a = π * (τ * a) := by ring
  have hp := Real.pi_pos
  have hx0 : 0 ≤ π * τ * a := by rw [e]; exact mul_nonneg hp.le (mul_nonneg hτ ha.le)
  have hx1 : π * τ * a ≤ 2 * π / 3 := by rw [e]; nlinarith
  have h3 := one_third_le_sinc _ hx0 hx1
  have hle : a ≤ 3 * scaledSinc (π * τ) a := by unfold scaledSinc; nlinarith
  rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul hle hle ha.le (by positivity)]

end LogCosecantProfile
end MonopoleEquations
