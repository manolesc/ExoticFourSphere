import MonopoleEquations.AreaEstimates.GluingHypotheses
import Mathlib
open scoped ContDiff Topology Real ComplexConjugate ENNReal
open Set Metric Filter MeasureTheory Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.EndCoordinateAreaEstimates
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

lemma two_div_pi_le_one : 2 / π ≤ 1 := by
  rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]

lemma two_div_pi_le_sinc_pi_mul {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) : 2 / π ≤ Real.sinc (π * y) := by
  rcases eq_or_lt_of_le h0 with rfl | hy
  · simp [two_div_pi_le_one]
  · have hpy : 0 < π * y := by positivity
    rw [Real.sinc_of_ne_zero hpy.ne', le_div_iff₀ hpy]
    have := Real.mul_le_sin (x := π * y) hpy.le (by nlinarith [Real.pi_pos])
    have e : 2 / π * (π * y) = 2 / π * (π * y) := rfl
    linarith

lemma log_two_div_pi_le_log_sinc_pi_mul {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    Real.log (2 / π) ≤ Real.log (Real.sinc (π * y)) :=
  Real.log_le_log (by positivity) (two_div_pi_le_sinc_pi_mul h0 h1)

lemma log_sinc_pi_mul_nonpos {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) : Real.log (Real.sinc (π * y)) ≤ 0 :=
  Real.log_nonpos ((by positivity : (0:ℝ) ≤ 2 / π).trans (two_div_pi_le_sinc_pi_mul h0 h1)) (Real.sinc_le_one _)

lemma neg_log_two_le_log_one_sub {y : ℝ} (h1 : y ≤ 1 / 2) : -Real.log 2 ≤ Real.log (1 - y) := by
  have : Real.log (1 / 2) ≤ Real.log (1 - y) := Real.log_le_log (by norm_num) (by linarith)
  simpa [Real.log_inv] using this

def profileConstant : ℝ := Real.log 2 - Real.log (2 / π)

lemma regularizedLogSincProfile_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) : regularizedLogSincProfile y ≤ -Real.log (2 / π) := by
  unfold regularizedLogSincProfile
  have := log_two_div_pi_le_log_sinc_pi_mul h0 h1
  have : Real.log (1 - y) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  linarith

lemma neg_regularizedLogSincProfile_le_log_two {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) : -regularizedLogSincProfile y ≤ Real.log 2 := by
  unfold regularizedLogSincProfile
  have := log_sinc_pi_mul_nonpos h0 h1
  have := neg_log_two_le_log_one_sub h1
  linarith

lemma logSincProfile_one_sub_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) : logSincProfile (1 - s) ≤ profileConstant := by
  unfold logSincProfile profileConstant
  rw [show 1 - (1 - s) = s by ring]
  have := log_two_div_pi_le_log_sinc_pi_mul h0 h1
  have := neg_log_two_le_log_one_sub h1
  linarith

lemma neg_logSincProfile_one_sub_nonpos {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) : -logSincProfile (1 - s) ≤ 0 := by
  unfold logSincProfile
  rw [show 1 - (1 - s) = s by ring]
  have := log_sinc_pi_mul_nonpos h0 h1
  have : Real.log (1 - s) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  linarith

lemma selfInteractionTerm_le {A t l : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hl : 0 ≤ l) (h : t * (A + l) ≤ 1 / 2) :
    selfInteractionTerm A t l ≤ profileConstant := by
  unfold selfInteractionTerm profileConstant
  have h1 : 0 ≤ Real.log ((A + l) / A) := Real.log_nonneg (by rw [le_div_iff₀ hA]; linarith)
  have h2 := regularizedLogSincProfile_le (by positivity) h
  have h3 : t * A ≤ 1 / 2 := le_trans (by nlinarith) h
  have h4 := neg_regularizedLogSincProfile_le_log_two (by positivity) h3
  linarith

lemma farInteractionTerm_le {A t l : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hl : 0 ≤ l) (h : t * (A + l) ≤ 1 / 2) :
    farInteractionTerm A t l ≤ profileConstant := by
  unfold farInteractionTerm
  have h3 : t * A ≤ 1 / 2 := le_trans (by nlinarith) h
  have := logSincProfile_one_sub_le (by positivity) h
  have := neg_logSincProfile_one_sub_nonpos (by positivity : 0 ≤ t * A) h3
  linarith

lemma smoothRamp_nonneg {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : 0 ≤ smoothRamp a x := by
  unfold smoothRamp
  rcases le_or_gt x a with h | h
  · have h0 : smoothStep (x - a) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [h0]; simp
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)

lemma smoothRamp_le_max {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : smoothRamp a x ≤ max x 0 := by
  unfold smoothRamp
  rcases le_or_gt x a with h | h
  · have h0 : smoothStep (x - a) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [h0]; simp
  · have := Real.smoothTransition.le_one (x - a)
    have := Real.smoothTransition.nonneg (x - a)
    have : x * smoothStep (x - a) ≤ x := by nlinarith
    exact this.trans (le_max_left _ _)

lemma smoothRamp_eq_self_of_add_one_le {a x : ℝ} (h : a + 1 ≤ x) : smoothRamp a x = x := by
  unfold smoothRamp
  have h1 : smoothStep (x - a) = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  rw [h1]; ring

lemma lt_of_lt_smoothRamp {a x s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (h : s < smoothRamp a x) : s < x := by
  have := smoothRamp_le_max ha x
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx] at this; linarith
  · rw [max_eq_left hx] at this; linarith

end MonopoleEquations.EndCoordinateAreaEstimates
