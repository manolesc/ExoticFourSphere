import MonopoleEquations.ControlledCharts.GluedFrameCarrying
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DepthFaceBounds
open MonopoleEquations.BubbleGluing

theorem smoothStep_of_nonpos {x : ℝ} (h : x ≤ 0) : smoothStep x = 0 := Real.smoothTransition.zero_of_nonpos h
theorem smoothStep_of_one_le {x : ℝ} (h : 1 ≤ x) : smoothStep x = 1 := Real.smoothTransition.one_of_one_le h

theorem smoothRamp_le_max_zero (a s : ℝ) : smoothRamp a s ≤ max s 0 := by
  unfold smoothRamp
  have h0 : 0 ≤ smoothStep (s - a) := Real.smoothTransition.nonneg _
  have h1 : smoothStep (s - a) ≤ 1 := Real.smoothTransition.le_one _
  rcases le_or_gt s 0 with hs | hs
  · have : s * smoothStep (s - a) ≤ 0 := by nlinarith
    exact le_trans this (le_max_right _ _)
  · have : s * smoothStep (s - a) ≤ s := by nlinarith
    exact le_trans this (le_max_left _ _)

theorem abs_smoothRamp_sub_max_le (a s : ℝ) : |smoothRamp a s - max s 0| ≤ |a| + 1 := by
  unfold smoothRamp
  have h0 : 0 ≤ smoothStep (s - a) := Real.smoothTransition.nonneg _
  have h1 : smoothStep (s - a) ≤ 1 := Real.smoothTransition.le_one _
  have ha1 := le_abs_self a
  have ha2 := neg_abs_le a
  rcases le_or_gt s a with hsa | hsa
  · rw [smoothStep_of_nonpos (by linarith)]
    rcases le_total s 0 with hs | hs
    · rw [max_eq_right hs]; simp; positivity
    · rw [max_eq_left hs, abs_le]; constructor <;> nlinarith
  · rcases le_or_gt (a + 1) s with hs1 | hs1
    · rw [smoothStep_of_one_le (by linarith)]
      rcases le_total s 0 with hs | hs
      · rw [max_eq_right hs, abs_le]; constructor <;> nlinarith
      · rw [max_eq_left hs, abs_le]; constructor <;> nlinarith
    · rcases le_total s 0 with hs | hs
      · rw [max_eq_right hs, abs_le]; constructor <;> nlinarith
      · rw [max_eq_left hs, abs_le]; constructor <;> nlinarith

theorem abs_smoothRamp_sub_smoothRamp_le (a b s : ℝ) : |smoothRamp a s - smoothRamp b s| ≤ |a| + |b| + 2 := by
  have h1 := abs_smoothRamp_sub_max_le a s
  have h2 := abs_smoothRamp_sub_max_le b s
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem abs_log_le_one_of_half_le_of_le_three_halves {t : ℝ} (h1 : 1 / 2 ≤ t) (h2 : t ≤ 3 / 2) : |Real.log t| ≤ 1 := by
  have ht : 0 < t := by linarith
  have u1 := Real.log_le_sub_one_of_pos ht
  have u2 := Real.one_sub_inv_le_log_of_pos ht
  have : t⁻¹ ≤ 2 := by rw [inv_le_comm₀ ht (by norm_num)]; linarith
  rw [abs_le]; constructor <;> linarith

theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have := Real.add_one_le_exp (1 : ℝ); linarith

theorem logNorm_sub_one_le (w : ℂ) : logNorm (w - 1) ≤ Real.log 2 + max (logNorm w) 0 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hw : w = 1
  · subst hw; simp [logNorm]; positivity
  have hpos : 0 < ‖w - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
  have hle : ‖w - 1‖ ≤ 2 * max ‖w‖ 1 := by
    have := norm_sub_le w 1
    rw [norm_one] at this
    have := le_max_left ‖w‖ 1
    have := le_max_right ‖w‖ 1
    linarith
  unfold logNorm
  calc Real.log ‖w - 1‖ ≤ Real.log (2 * max ‖w‖ 1) := Real.log_le_log hpos hle
    _ = Real.log 2 + Real.log (max ‖w‖ 1) := by
        rw [Real.log_mul (by norm_num) (by positivity)]
    _ ≤ Real.log 2 + max (Real.log ‖w‖) 0 := by
        gcongr
        rcases le_total ‖w‖ 1 with h | h
        · rw [max_eq_right h, Real.log_one]; exact le_max_right _ _
        · rw [max_eq_left h]; exact le_max_left _ _

end MonopoleEquations.DepthFaceBounds
