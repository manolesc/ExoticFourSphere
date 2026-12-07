import MonopoleEquations.ControlledCharts.EndConstantConditions
open scoped Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace PotentialUpperBound
open BubbleGluing

theorem exp_basePotential_zero_le_near_zero {c : ConstantChoice} {D : TubeFace} (h : EndConstantConditions c D) (w : ℂ) (hw0 : w ≠ 0)
    (hw : ‖w‖ < Real.exp (-(2 * (c.terminalDepth + 1) + 2))) :
    Real.exp (c.basePotential 0 D w) ≤ 4 * 2 ^ 2 * c.lengthOffset ^ 2 * (1 / (‖w‖ ^ 2 * Real.log ‖w‖ ^ 2)) := by
  have hT : 0 ≤ c.terminalDepth + 1 := by linarith [h.three_le_initialDepth, h.initialDepth_add_one_le_terminalDepth]
  have hx : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hl : Real.log ‖w‖ < -(2 * (c.terminalDepth + 1) + 2) := (Real.log_lt_iff_lt_exp hx).2 hw
  have hw3 : ‖w‖ ≤ 1 / 3 := hw.le.trans (exp_neg_two_mul_add_two_le_one_third _ hT)
  have hA : 0 < c.lengthOffset := by linarith [h.one_le_lengthOffset]
  cases hV : isVertical D
  · have hbd : endDepth D 0 w = -2 * Real.log ‖w‖ := by simp [endDepth, hV, logNorm]
    have hz : endCoordinate D 0 = fun w => w := by funext w; simp [endCoordinate, hV]
    rw [basePotential_zero_eq_of_le_endDepth h 0 w (by rw [hbd]; linarith), hz, deriv_id'']
    refine exp_two_logNorm_sub_log_le ‖w‖ _ c.lengthOffset 2 _ hx (one_div_ne_zero hw0) ?_ hA
      (by linarith : Real.log ‖w‖ < 0).ne ?_
    · rw [norm_div, norm_one]; gcongr; norm_num
    · rw [hbd, abs_of_neg (by linarith)]; linarith
  · have h2w : ‖(2:ℂ) - w‖ ≥ 1 := by
      have := norm_sub_norm_le (2:ℂ) w
      rw [complex_norm_two] at this
      linarith
    have h2w0 : (2:ℂ) - w ≠ 0 := fun e => by rw [e, norm_zero] at h2w; linarith
    have hv0 : transitionAtZero w ≠ 0 := by
      simp only [transitionAtZero]; exact div_ne_zero (mul_ne_zero two_ne_zero hw0) h2w0
    have hnv : ‖transitionAtZero w‖ ≤ 2 * ‖w‖ := by
      simp only [transitionAtZero]; rw [norm_div, norm_mul, complex_norm_two, div_le_iff₀ (by linarith)]; nlinarith
    have hlv : Real.log ‖transitionAtZero w‖ ≤ Real.log 2 + Real.log ‖w‖ := by
      rw [← Real.log_mul (by norm_num) hx.ne']
      exact Real.log_le_log (norm_pos_iff.2 hv0) hnv
    have hl2 := Real.log_two_lt_d9
    have hbd : endDepth D 0 w = -Real.log ‖transitionAtZero w‖ := by simp [endDepth, hV, logNorm]
    have hz : endCoordinate D 0 = transitionAtZero := by funext w; simp [endCoordinate, hV]
    have hd : HasDerivAt (fun y : ℂ => 2 * y / (2 - y))
        ((2 * 1 * (2 - w) - 2 * w * (0 - 1)) / (2 - w) ^ 2) w :=
      ((hasDerivAt_id' w).const_mul (2:ℂ)).div
        ((hasDerivAt_const w (2:ℂ)).sub (hasDerivAt_id' w)) h2w0
    have hr : deriv transitionAtZero w / transitionAtZero w = 2 / (w * (2 - w)) := by
      rw [show transitionAtZero = (fun y : ℂ => 2 * y / (2 - y)) from rfl, hd.deriv]
      beta_reduce; field_simp; ring
    rw [basePotential_zero_eq_of_le_endDepth h 0 w (by rw [hbd]; linarith), hz, hr]
    refine exp_two_logNorm_sub_log_le ‖w‖ _ c.lengthOffset 2 _ hx (div_ne_zero two_ne_zero (mul_ne_zero hw0 h2w0)) ?_ hA
      (by linarith : Real.log ‖w‖ < 0).ne ?_
    · rw [norm_div, norm_mul, complex_norm_two, div_le_div_iff₀ (by positivity) hx]; nlinarith
    · rw [hbd, abs_of_neg (by linarith)]; linarith

theorem exp_basePotential_zero_le_near_one {c : ConstantChoice} {D : TubeFace} (h : EndConstantConditions c D) (w : ℂ) (hw0 : w ≠ 1)
    (hw : ‖w - 1‖ < Real.exp (-(2 * (c.terminalDepth + 1) + 2))) :
    Real.exp (c.basePotential 0 D w) ≤ 4 * 2 ^ 2 * c.lengthOffset ^ 2 * (1 / (‖w - 1‖ ^ 2 * Real.log ‖w - 1‖ ^ 2)) := by
  have hT : 0 ≤ c.terminalDepth + 1 := by linarith [h.three_le_initialDepth, h.initialDepth_add_one_le_terminalDepth]
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.2 hw0
  have hx : 0 < ‖w - 1‖ := norm_pos_iff.2 hw1
  have hl : Real.log ‖w - 1‖ < -(2 * (c.terminalDepth + 1) + 2) := (Real.log_lt_iff_lt_exp hx).2 hw
  have hw3 : ‖w - 1‖ ≤ 1 / 3 := hw.le.trans (exp_neg_two_mul_add_two_le_one_third _ hT)
  have hA : 0 < c.lengthOffset := by linarith [h.one_le_lengthOffset]
  have h2w : ‖w + 1‖ ≥ 1 := by
    have := norm_sub_le (w + 1) (w - 1)
    rw [show w + 1 - (w - 1) = (2:ℂ) by ring, complex_norm_two] at this
    linarith
  have h2w0 : w + 1 ≠ 0 := fun e => by rw [e, norm_zero] at h2w; linarith
  have hv0 : localCoordAtOne w ≠ 0 := by
    simp only [localCoordAtOne]; exact div_ne_zero (mul_ne_zero two_ne_zero hw1) h2w0
  have hnv : ‖localCoordAtOne w‖ ≤ 2 * ‖w - 1‖ := by
    simp only [localCoordAtOne]; rw [norm_div, norm_mul, complex_norm_two, div_le_iff₀ (by linarith)]; nlinarith
  have hlv : Real.log ‖localCoordAtOne w‖ ≤ Real.log 2 + Real.log ‖w - 1‖ := by
    rw [← Real.log_mul (by norm_num) hx.ne']
    exact Real.log_le_log (norm_pos_iff.2 hv0) hnv
  have hl2 := Real.log_two_lt_d9
  have hbd : endDepth D 2 w = -Real.log ‖localCoordAtOne w‖ := by cases hV : isVertical D <;> simp [endDepth, hV, logNorm]
  have hz : endCoordinate D 2 = localCoordAtOne := by funext w; cases hV : isVertical D <;> simp [endCoordinate, hV]
  have hd : HasDerivAt (fun y : ℂ => 2 * (y - 1) / (y + 1))
      ((2 * 1 * (w + 1) - 2 * (w - 1) * 1) / (w + 1) ^ 2) w :=
    (((hasDerivAt_id' w).sub_const (1:ℂ)).const_mul (2:ℂ)).div
      ((hasDerivAt_id' w).add_const (1:ℂ)) h2w0
  have hr : deriv localCoordAtOne w / localCoordAtOne w = 2 / ((w - 1) * (w + 1)) := by
    rw [show localCoordAtOne = (fun y : ℂ => 2 * (y - 1) / (y + 1)) from rfl, hd.deriv]
    beta_reduce; field_simp; ring
  rw [basePotential_zero_eq_of_le_endDepth h 2 w (by rw [hbd]; linarith), hz, hr]
  refine exp_two_logNorm_sub_log_le ‖w - 1‖ _ c.lengthOffset 2 _ hx (div_ne_zero two_ne_zero (mul_ne_zero hw1 h2w0)) ?_ hA
    (by linarith : Real.log ‖w - 1‖ < 0).ne ?_
  · rw [norm_div, norm_mul, complex_norm_two, div_le_div_iff₀ (by positivity) hx]; nlinarith
  · rw [hbd, abs_of_neg (by linarith)]; linarith

end PotentialUpperBound
end MonopoleEquations
