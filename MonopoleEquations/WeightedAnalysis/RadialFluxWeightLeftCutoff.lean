import Mathlib

open scoped ContDiff
noncomputable section
namespace MonopoleEquations
namespace RadialFluxWeight

def leftCutoff (x : ℝ) : ℝ := Real.smoothTransition (-x - 1)
def integralLeftCutoff (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, leftCutoff t

theorem contDiff_leftCutoff : ContDiff ℝ ∞ leftCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_id.neg.sub contDiff_const)
theorem continuous_leftCutoff : Continuous leftCutoff := contDiff_leftCutoff.continuous
theorem leftCutoff_nonneg (x : ℝ) : 0 ≤ leftCutoff x := Real.smoothTransition.nonneg _
theorem leftCutoff_le_one (x : ℝ) : leftCutoff x ≤ 1 := Real.smoothTransition.le_one _
theorem leftCutoff_eq_zero_of_neg_one_le {x : ℝ} (h : -1 ≤ x) : leftCutoff x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
theorem leftCutoff_eq_one_of_le_neg_two {x : ℝ} (h : x ≤ -2) : leftCutoff x = 1 := Real.smoothTransition.one_of_one_le (by linarith)

theorem intervalIntegrable_leftCutoff (a b : ℝ) : IntervalIntegrable leftCutoff MeasureTheory.volume a b := continuous_leftCutoff.intervalIntegrable a b

theorem hasDerivAt_integralLeftCutoff (x : ℝ) : HasDerivAt integralLeftCutoff (leftCutoff x) x :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_leftCutoff 0 x)
    (continuous_leftCutoff.stronglyMeasurableAtFilter _ _) continuous_leftCutoff.continuousAt

theorem deriv_integralLeftCutoff : deriv integralLeftCutoff = leftCutoff := funext fun x => (hasDerivAt_integralLeftCutoff x).deriv

theorem contDiff_integralLeftCutoff : ContDiff ℝ ∞ integralLeftCutoff :=
  contDiff_infty_iff_deriv.2 ⟨fun x => (hasDerivAt_integralLeftCutoff x).differentiableAt, by rw [deriv_integralLeftCutoff]; exact contDiff_leftCutoff⟩

theorem integralLeftCutoff_eq_zero_of_neg_one_le {x : ℝ} (h : -1 ≤ x) : integralLeftCutoff x = 0 := by
  unfold integralLeftCutoff
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)), intervalIntegral.integral_zero]
  intro t ht
  apply leftCutoff_eq_zero_of_neg_one_le
  rcases Set.mem_uIcc.1 ht with h' | h' <;> linarith [h'.1, h'.2]

theorem integralLeftCutoff_eq_neg_integral (x : ℝ) : integralLeftCutoff x = -∫ t in x..0, leftCutoff t := intervalIntegral.integral_symm _ _

theorem integralLeftCutoff_sub_self_eq_integral (x : ℝ) : integralLeftCutoff x - x = ∫ t in x..0, (1 - leftCutoff t) := by
  rw [integralLeftCutoff_eq_neg_integral, intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (intervalIntegrable_leftCutoff _ _),
    intervalIntegral.integral_const]
  simp only [smul_eq_mul, mul_one]
  ring

theorem le_integralLeftCutoff_of_nonpos {x : ℝ} (hx : x ≤ 0) : x ≤ integralLeftCutoff x := by
  have : 0 ≤ ∫ t in x..0, (1 - leftCutoff t) :=
    intervalIntegral.integral_nonneg hx (fun t _ => by linarith [leftCutoff_le_one t])
  linarith [integralLeftCutoff_sub_self_eq_integral x]

theorem integralLeftCutoff_nonpos (x : ℝ) : integralLeftCutoff x ≤ 0 := by
  rcases le_total (-1) x with h | h
  · rw [integralLeftCutoff_eq_zero_of_neg_one_le h]
  · rw [integralLeftCutoff_eq_neg_integral]
    have : 0 ≤ ∫ t in x..0, leftCutoff t := intervalIntegral.integral_nonneg (by linarith : x ≤ 0) (fun t _ => leftCutoff_nonneg t)
    linarith

theorem integralLeftCutoff_eq_add_of_le_neg_two {x : ℝ} (hx : x ≤ -2) : integralLeftCutoff x = x + (integralLeftCutoff (-2) + 2) := by
  have h1 := intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_leftCutoff 0 (-2)) (intervalIntegrable_leftCutoff (-2) x)
  have h2 : ∫ t in (-2 : ℝ)..x, leftCutoff t = ∫ t in (-2 : ℝ)..x, (1 : ℝ) :=
    intervalIntegral.integral_congr (fun t ht => leftCutoff_eq_one_of_le_neg_two (by
      rcases Set.mem_uIcc.1 ht with h | h <;> linarith [h.1, h.2]))
  rw [h2, intervalIntegral.integral_const] at h1
  simp only [smul_eq_mul, mul_one] at h1
  unfold integralLeftCutoff
  linarith

theorem integralLeftCutoff_le_add_two {x : ℝ} (hx : x ≤ 0) : integralLeftCutoff x ≤ x + 2 := by
  rcases le_total (-2) x with h | h
  · have : ∫ t in x..0, (1 - leftCutoff t) ≤ ∫ t in x..0, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hx (continuous_const.intervalIntegrable _ _ |>.sub (intervalIntegrable_leftCutoff _ _))
        (continuous_const.intervalIntegrable _ _) (fun t _ => by linarith [leftCutoff_nonneg t])
    rw [intervalIntegral.integral_const] at this
    simp only [smul_eq_mul, mul_one] at this
    linarith [integralLeftCutoff_sub_self_eq_integral x]
  · rw [integralLeftCutoff_eq_add_of_le_neg_two h]
    linarith [integralLeftCutoff_nonpos (-2)]

end RadialFluxWeight
end MonopoleEquations
