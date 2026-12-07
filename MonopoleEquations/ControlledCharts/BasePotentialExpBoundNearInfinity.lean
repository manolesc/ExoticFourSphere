import MonopoleEquations.ControlledCharts.EndConstantConditions
open scoped Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace PotentialUpperBound
open BubbleGluing

theorem exp_basePotential_zero_le_near_infty {c : ConstantChoice} {D : TubeFace} (h : EndConstantConditions c D) (w : ℂ)
    (hw : Real.exp (2 * (c.terminalDepth + 1) + 2) < ‖w‖) :
    Real.exp (c.basePotential 0 D w) ≤ 4 * 2 ^ 2 * c.lengthOffset ^ 2 * (1 / (‖w‖ ^ 2 * Real.log ‖w‖ ^ 2)) := by
  have hT : 0 ≤ c.terminalDepth + 1 := by linarith [h.three_le_initialDepth, h.initialDepth_add_one_le_terminalDepth]
  have hw3 : 3 ≤ ‖w‖ := (three_le_exp_two_mul_add_two _ hT).trans hw.le
  have hx : 0 < ‖w‖ := by linarith
  have hw0 : w ≠ 0 := norm_pos_iff.1 hx
  have hl : 2 * (c.terminalDepth + 1) + 2 < Real.log ‖w‖ := (Real.lt_log_iff_exp_lt hx).2 hw
  have hA : 0 < c.lengthOffset := by linarith [h.one_le_lengthOffset]
  have hl2 := Real.log_two_lt_d9
  cases hV : isVertical D
  · have hbd : endDepth D 1 w = 2 * Real.log ‖w‖ := by simp [endDepth, hV, logNorm]
    have hz : endCoordinate D 1 = fun w => w⁻¹ := by funext w; simp [endCoordinate, hV]
    have hr : deriv (fun w : ℂ => w⁻¹) w / w⁻¹ = -w⁻¹ := by rw [deriv_inv]; field_simp
    rw [basePotential_zero_eq_of_le_endDepth h 1 w (by rw [hbd]; linarith), hz, hr]
    refine exp_two_logNorm_sub_log_le ‖w‖ _ c.lengthOffset 2 _ hx (neg_ne_zero.2 (inv_ne_zero hw0)) ?_ hA (by linarith : 0 < Real.log ‖w‖).ne' ?_
    · rw [norm_neg, norm_inv, ← one_div]; gcongr; norm_num
    · rw [hbd, abs_of_pos (by linarith)]; linarith
  · have h2w : ‖(2:ℂ) * w - 1‖ ≥ ‖w‖ := by
      have := norm_sub_norm_le ((2:ℂ) * w) 1; rw [norm_mul, complex_norm_two, norm_one] at this; linarith
    have h2w0 : (2:ℂ) * w - 1 ≠ 0 := fun e => by rw [e, norm_zero] at h2w; linarith
    have hv0 : transitionAtInfinity w ≠ 0 := by simp only [transitionAtInfinity]; exact div_ne_zero two_ne_zero h2w0
    have hnv : ‖transitionAtInfinity w‖ ≤ 2 / ‖w‖ := by
      simp only [transitionAtInfinity]; rw [norm_div, complex_norm_two]; exact div_le_div_of_nonneg_left (by norm_num) hx h2w
    have hlv : Real.log ‖transitionAtInfinity w‖ ≤ Real.log 2 - Real.log ‖w‖ := by
      rw [← Real.log_div (by norm_num) hx.ne']; exact Real.log_le_log (norm_pos_iff.2 hv0) hnv
    have hbd : endDepth D 1 w = -Real.log ‖transitionAtInfinity w‖ := by simp [endDepth, hV, logNorm]
    have hz : endCoordinate D 1 = transitionAtInfinity := by funext w; simp [endCoordinate, hV]
    have hd : HasDerivAt (fun y : ℂ => 2 / (2 * y - 1)) ((0 * (2 * w - 1) - 2 * (2 * 1)) / (2 * w - 1) ^ 2) w :=
      (hasDerivAt_const w (2:ℂ)).div (((hasDerivAt_id' w).const_mul (2:ℂ)).sub_const (1:ℂ)) h2w0
    have hr : deriv transitionAtInfinity w / transitionAtInfinity w = -2 / (2 * w - 1) := by
      rw [show transitionAtInfinity = (fun y : ℂ => 2 / (2 * y - 1)) from rfl, hd.deriv]; beta_reduce; field_simp; ring
    rw [basePotential_zero_eq_of_le_endDepth h 1 w (by rw [hbd]; linarith), hz, hr]
    refine exp_two_logNorm_sub_log_le ‖w‖ _ c.lengthOffset 2 _ hx (div_ne_zero (neg_ne_zero.2 two_ne_zero) h2w0) ?_ hA
      (by linarith : 0 < Real.log ‖w‖).ne' ?_
    · rw [norm_div, norm_neg, complex_norm_two]; exact div_le_div_of_nonneg_left (by norm_num) hx h2w
    · rw [hbd, abs_of_pos (by linarith)]; linarith

end PotentialUpperBound
end MonopoleEquations
