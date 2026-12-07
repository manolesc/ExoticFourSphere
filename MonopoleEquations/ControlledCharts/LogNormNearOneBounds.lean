import MonopoleEquations.ControlledCharts.SmoothRampLogEstimates
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DepthFaceBounds
open MonopoleEquations.BubbleGluing

theorem exp_one_lt_three : Real.exp 1 < 3 := by
  have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith

theorem logNorm_localCoordAtOne (w : ℂ) (h1 : w ≠ 1) (h2 : w + 1 ≠ 0) :
    logNorm (localCoordAtOne w) = Real.log 2 + logNorm (w - 1) - logNorm (w + 1) := by
  have a1 : ‖w - 1‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 h1)
  have a2 : ‖w + 1‖ ≠ 0 := norm_ne_zero_iff.2 h2
  unfold logNorm localCoordAtOne
  rw [norm_div, norm_mul, Real.log_div (by simpa using a1) a2, Real.log_mul (by norm_num) a1]
  simp

theorem abs_norm_sub_one_le_norm_sub_one (w : ℂ) : |‖w‖ - 1| ≤ ‖w - 1‖ := by
  have := abs_norm_sub_norm_le w 1; simpa using this

theorem norm_add_one_le (w : ℂ) : ‖w + 1‖ ≤ ‖w‖ + 1 := by
  have := norm_add_le w 1; simpa using this

theorem bound_of_norm_eq_of_abs_logNorm_le_one (w w' : ℂ) (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hn : ‖w'‖ = ‖w‖) (heq : |logNorm w| ≤ 1 → w' = w) :
    |-2 * logNorm (w - 1) + 2 * max (logNorm w) 0 - 2 * max (-logNorm (localCoordAtOne w')) 0| ≤ 8 := by
  have hR : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have e2 := two_le_exp_one
  have e3 := exp_one_lt_three
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have hpos1 : 0 < ‖w - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hw1)
  by_cases hA : |logNorm w| ≤ 1
  · rw [heq hA]
    have hRle : ‖w‖ ≤ Real.exp 1 := (Real.log_le_iff_le_exp hR).1 (le_of_abs_le hA)
    have hy0 : 0 ≤ max (logNorm w) 0 := le_max_right _ _
    have hy1 : max (logNorm w) 0 ≤ 1 := max_le (le_of_abs_le hA) (by norm_num)
    have hx3 : logNorm (w - 1) ≤ 3 := by
      have := Real.log_le_sub_one_of_pos hpos1
      have := norm_sub_le w 1
      simp only [norm_one] at this
      unfold logNorm; linarith
    have key : |logNorm (w - 1) + max (-logNorm (localCoordAtOne w)) 0| ≤ 3 := by
      rw [abs_le]; constructor
      · by_cases h1 : 1 ≤ ‖w - 1‖
        · have : 0 ≤ logNorm (w - 1) := Real.log_nonneg h1
          have := le_max_right (-logNorm (localCoordAtOne w)) 0
          linarith
        · have hp : 1 ≤ ‖w + 1‖ := by
            have := norm_sub_le (w + 1) (w - 1)
            have e : w + 1 - (w - 1) = 2 := by ring
            rw [e] at this; simp at this; linarith
          have h2 : w + 1 ≠ 0 := by intro h; rw [h] at hp; norm_num at hp
          have := logNorm_localCoordAtOne w hw1 h2
          have : 0 ≤ logNorm (w + 1) := Real.log_nonneg hp
          have := le_max_left (-logNorm (localCoordAtOne w)) 0
          linarith
      · rcases le_total (-logNorm (localCoordAtOne w)) 0 with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h]
          by_cases h2 : w + 1 = 0
          · have : w = -1 := by linear_combination h2
            have : logNorm (localCoordAtOne w) = 0 := by rw [this]; simp [localCoordAtOne, logNorm]
            linarith
          · have := logNorm_localCoordAtOne w hw1 h2
            have hp2 : 0 < ‖w + 1‖ := norm_pos_iff.2 h2
            have := Real.log_le_sub_one_of_pos hp2
            have := norm_add_one_le w
            unfold logNorm at *; linarith
    have : -2 * logNorm (w - 1) + 2 * max (logNorm w) 0 - 2 * max (-logNorm (localCoordAtOne w)) 0 =
      2 * max (logNorm w) 0 - 2 * (logNorm (w - 1) + max (-logNorm (localCoordAtOne w)) 0) := by ring
    rw [this]
    rw [abs_le] at key ⊢; constructor <;> linarith [key.1, key.2]
  · rw [not_le] at hA
    have hsz : 2 ≤ ‖w‖ ∨ ‖w‖ ≤ 1 / 2 := by
      rcases lt_abs.1 hA with h | h
      · left
        have := (Real.lt_log_iff_exp_lt hR).1 h
        linarith
      · right
        have h' : Real.log ‖w‖ < -1 := by unfold logNorm at h; linarith
        have := (Real.log_lt_iff_lt_exp hR).1 h'
        have : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
        linarith
    have hM : max (-logNorm (localCoordAtOne w')) 0 ≤ 3 := by
      apply max_le _ (by norm_num)
      have ha := abs_norm_sub_one_le_norm_sub_one w'
      have hb := norm_add_one_le w'
      rw [hn] at ha hb
      have h8 : ‖w' + 1‖ ≤ 8 * ‖w' - 1‖ := by
        rcases hsz with h | h
        · rw [abs_of_nonneg (by linarith)] at ha; linarith
        · rw [abs_of_nonpos (by linarith)] at ha; linarith
      have hb0 : 0 < ‖w' + 1‖ := by
        rcases hsz with h | h
        · have := norm_sub_norm_le w' (-1); simp [hn] at this; linarith
        · have := norm_sub_norm_le (1 : ℂ) (-w'); simp [hn] at this
          have e : (1 : ℂ) + w' = w' + 1 := by ring
          rw [e] at this; linarith
      have ht : 1 / 4 ≤ ‖localCoordAtOne w'‖ := by
        unfold localCoordAtOne
        rw [norm_div, norm_mul]
        have : ‖(2 : ℂ)‖ = 2 := by simp
        rw [this, le_div_iff₀ (by simpa using hb0)]
        linarith
      have htp : 0 < ‖localCoordAtOne w'‖ := by linarith
      have := Real.log_le_sub_one_of_pos (inv_pos.2 htp)
      rw [Real.log_inv] at this
      have : ‖localCoordAtOne w'‖⁻¹ ≤ 4 := by rw [inv_le_comm₀ htp (by norm_num)]; linarith
      unfold logNorm; linarith
    have hM0 : 0 ≤ max (-logNorm (localCoordAtOne w')) 0 := le_max_right _ _
    have hx : |logNorm (w - 1) - max (logNorm w) 0| ≤ 1 := by
      have ha := abs_norm_sub_one_le_norm_sub_one w
      have hb := norm_sub_le w 1
      simp only [norm_one] at hb
      rcases hsz with h | h
      · have hy : 0 ≤ logNorm w := Real.log_nonneg (by linarith)
        rw [max_eq_left hy]
        have : logNorm (w - 1) - logNorm w = Real.log (‖w - 1‖ / ‖w‖) := by
          unfold logNorm; rw [Real.log_div hpos1.ne' hR.ne']
        rw [this]
        rw [abs_of_nonneg (by linarith)] at ha
        apply abs_log_le_one_of_half_le_of_le_three_halves
        · rw [le_div_iff₀ hR]; linarith
        · rw [div_le_iff₀ hR]; linarith
      · have hy : logNorm w ≤ 0 := Real.log_nonpos hR.le (by linarith)
        rw [max_eq_right hy, sub_zero]
        rw [abs_of_nonpos (by linarith)] at ha
        apply abs_log_le_one_of_half_le_of_le_three_halves <;> linarith
    have : -2 * logNorm (w - 1) + 2 * max (logNorm w) 0 - 2 * max (-logNorm (localCoordAtOne w')) 0 =
      -2 * (logNorm (w - 1) - max (logNorm w) 0) - 2 * max (-logNorm (localCoordAtOne w')) 0 := by ring
    rw [this]
    rw [abs_le] at hx ⊢; constructor <;> linarith [hx.1, hx.2]

end MonopoleEquations.DepthFaceBounds
