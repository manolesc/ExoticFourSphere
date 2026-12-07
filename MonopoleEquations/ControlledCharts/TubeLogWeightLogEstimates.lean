import MonopoleEquations.ControlledCharts.TubeDepthEstimates
import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeLogWeightHeight
open MonopoleEquations.BubbleGluing

theorem smoothStep_eq_zero_of_nonpos {x : ℝ} (h : x ≤ 0) : smoothStep x = 0 := Real.smoothTransition.zero_of_nonpos h
theorem smoothStep_eq_one_of_one_le {x : ℝ} (h : 1 ≤ x) : smoothStep x = 1 := Real.smoothTransition.one_of_one_le h

theorem abs_smoothRamp_sub_max_le_add_one {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : |smoothRamp a s - max s 0| ≤ a + 1 := by
  unfold smoothRamp
  have h0 : 0 ≤ smoothStep (s - a) := Real.smoothTransition.nonneg _
  have h1 : smoothStep (s - a) ≤ 1 := Real.smoothTransition.le_one _
  rcases le_total s 0 with hs | hs
  · rw [smoothStep_eq_zero_of_nonpos (by linarith), max_eq_right hs]; simp; linarith
  · rw [max_eq_left hs]
    rcases le_or_gt (a + 1) s with hs1 | hs1
    · rw [smoothStep_eq_one_of_one_le (by linarith)]; simp; linarith
    · rw [abs_le]; constructor <;> nlinarith

theorem smoothRamp_eq_shifted_four (x : ℝ) : smoothRampFromFour x = smoothRamp 4 x := rfl

theorem logNorm_mul_ofReal {z : ℂ} (hz : z ≠ 0) {r : ℝ} (hr : 0 < r) :
    logNorm (z * (r : ℂ)) = logNorm z + Real.log r := by
  unfold logNorm
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Real.log_mul (norm_ne_zero_iff.2 hz) hr.ne']

theorem log_max_one_eq_max_log {r : ℝ} (hr : 0 < r) : Real.log (max r 1) = max (Real.log r) 0 := by
  rcases le_total r 1 with h | h
  · rw [max_eq_right h, Real.log_one, max_eq_right (Real.log_nonpos hr.le h)]
  · rw [max_eq_left h, max_eq_left (Real.log_nonneg h)]

theorem log_max_eq_max_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hx h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hy h)]

theorem log_norm_le_log_two_add_max_logNorm {u : ℂ} (z : ℂ) (hu : u ≠ 0) (h : ‖u‖ ≤ 1 + ‖z‖) :
    Real.log ‖u‖ ≤ Real.log 2 + max (logNorm z) 0 := by
  by_cases hz : z = 0
  · subst hz
    simp only [norm_zero, add_zero] at h
    simp only [logNorm, norm_zero, Real.log_zero, max_self, add_zero]
    calc Real.log ‖u‖ ≤ Real.log 1 := Real.log_le_log (norm_pos_iff.2 hu) h
      _ ≤ Real.log 2 := Real.log_le_log (by norm_num) (by norm_num)
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hle : ‖u‖ ≤ 2 * max ‖z‖ 1 := by
    have := le_max_left ‖z‖ 1
    have := le_max_right ‖z‖ 1
    linarith
  calc Real.log ‖u‖ ≤ Real.log (2 * max ‖z‖ 1) := Real.log_le_log (norm_pos_iff.2 hu) hle
    _ = Real.log 2 + Real.log (max ‖z‖ 1) := by
        rw [Real.log_mul (by norm_num) (by positivity)]
    _ = Real.log 2 + max (logNorm z) 0 := by rw [log_max_one_eq_max_log hz']; rfl

theorem abs_logNorm_one_sub_add_localCoordAtOne_le_log_two (z : ℂ) : |logNorm (1 - z) - max (logNorm z) 0 + max (-logNorm (localCoordAtOne z)) 0| ≤ Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases h0 : z = 0
  · subst h0; simp [localCoordAtOne, logNorm]
    rw [max_eq_right (by linarith)]; simp; exact hl2.le
  by_cases h1 : z = 1
  · subst h1; simp [localCoordAtOne, logNorm]; exact hl2.le
  by_cases h2 : z = -1
  · subst h2; simp [localCoordAtOne, logNorm]; norm_num
    rw [abs_of_nonneg hl2.le]
  have n1 : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have n2 : z + 1 ≠ 0 := by
    intro h; apply h2; linear_combination h
  have p1 : 0 < ‖1 - z‖ := norm_pos_iff.2 n1
  have p2 : 0 < ‖z + 1‖ := norm_pos_iff.2 n2
  have p0 : 0 < ‖z‖ := norm_pos_iff.2 h0
  have hXX : logNorm (localCoordAtOne z) = Real.log 2 + Real.log ‖1 - z‖ - Real.log ‖z + 1‖ := by
    unfold logNorm localCoordAtOne
    rw [norm_div, norm_mul, norm_sub_rev z 1, Complex.norm_two, Real.log_div (mul_ne_zero two_ne_zero p1.ne') p2.ne',
      Real.log_mul (by norm_num) p1.ne']
  have hb : Real.log ‖1 - z‖ ≤ Real.log 2 + max (logNorm z) 0 :=
    log_norm_le_log_two_add_max_logNorm z n1 (by simpa using norm_sub_le (1 : ℂ) z)
  have hm : Real.log ‖z + 1‖ ≤ Real.log 2 + max (logNorm z) 0 :=
    log_norm_le_log_two_add_max_logNorm z n2 (by simpa [add_comm] using norm_add_le z 1)
  have hmx : max (logNorm z) 0 ≤ max (Real.log ‖1 - z‖) (Real.log ‖z + 1‖) := by
    rw [← log_max_eq_max_log p1 p2]
    have hmp : 0 < max ‖1 - z‖ ‖z + 1‖ := lt_max_of_lt_left p1
    apply max_le
    · apply Real.log_le_log p0
      have e : (2 : ℂ) * z = (z + 1) - (1 - z) := by ring
      have : ‖(2 : ℂ) * z‖ ≤ ‖z + 1‖ + ‖1 - z‖ := by rw [e]; exact norm_sub_le _ _
      rw [norm_mul] at this; norm_num at this
      have := le_max_left ‖1 - z‖ ‖z + 1‖
      have := le_max_right ‖1 - z‖ ‖z + 1‖
      linarith
    · apply Real.log_nonneg
      have e : (2 : ℂ) = (1 - z) + (z + 1) := by ring
      have : ‖(2 : ℂ)‖ ≤ ‖1 - z‖ + ‖z + 1‖ := by rw [e]; exact norm_add_le _ _
      norm_num at this
      have := le_max_left ‖1 - z‖ ‖z + 1‖
      have := le_max_right ‖1 - z‖ ‖z + 1‖
      linarith
  rw [hXX]
  unfold logNorm at *
  set b := Real.log ‖1 - z‖
  set m := Real.log ‖z + 1‖
  set M := max (Real.log ‖z‖) 0
  rw [abs_le]
  rcases max_cases (-(Real.log 2 + b - m)) 0 with ⟨hX, hX0⟩ | ⟨hX, hX0⟩ <;> rw [hX] <;>
    rcases le_total b m with hbm | hbm
  · rw [max_eq_right hbm] at hmx; constructor <;> linarith
  · rw [max_eq_left hbm] at hmx; constructor <;> linarith
  · rw [max_eq_right hbm] at hmx; constructor <;> linarith
  · rw [max_eq_left hbm] at hmx; constructor <;> linarith

theorem two_le_exp_one : (2 : ℝ) ≤ Real.exp 1 := by
  have := Real.add_one_le_exp (1 : ℝ); linarith

theorem abs_logNorm_one_sub_sub_max_le_log_two (u : ℂ) (hu : 1 ≤ |logNorm u|) : |logNorm (1 - u) - max (logNorm u) 0| ≤ Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h0 : u ≠ 0 := by rintro rfl; simp [logNorm] at hu; linarith
  have pr : 0 < ‖u‖ := norm_pos_iff.2 h0
  have hup : logNorm (1 - u) ≤ Real.log 2 + max (logNorm u) 0 := by
    by_cases h1 : u = 1
    · subst h1; simp [logNorm]; positivity
    exact log_norm_le_log_two_add_max_logNorm u (sub_ne_zero.2 (Ne.symm h1)) (by simpa using norm_sub_le (1 : ℂ) u)
  have e2 := two_le_exp_one
  have hlow : ‖u‖ - 1 ≤ ‖1 - u‖ := by
    have := norm_sub_norm_le u 1; rw [norm_one, norm_sub_rev] at this; exact this
  have hlow' : 1 - ‖u‖ ≤ ‖1 - u‖ := by
    have := norm_sub_norm_le (1 : ℂ) u; rw [norm_one] at this; exact this
  unfold logNorm at *
  rcases le_abs'.1 hu with h | h
  · have hr : ‖u‖ ≤ Real.exp (-1) := by
      rw [← Real.log_le_iff_le_exp pr]; exact h
    have hr2 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg]; rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    have hl0 : Real.log ‖u‖ ≤ 0 := by linarith
    rw [max_eq_right hl0]
    have : Real.log (1 / 2) ≤ Real.log ‖1 - u‖ := Real.log_le_log (by norm_num) (by linarith)
    rw [one_div, Real.log_inv] at this
    rw [max_eq_right hl0] at hup
    rw [abs_le]; constructor <;> linarith
  · have hr : Real.exp 1 ≤ ‖u‖ := by
      rw [← Real.le_log_iff_exp_le pr]; exact h
    have hl0 : 0 ≤ Real.log ‖u‖ := by linarith
    rw [max_eq_left hl0]
    rw [max_eq_left hl0] at hup
    have : Real.log (‖u‖ / 2) ≤ Real.log ‖1 - u‖ := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_div pr.ne' (by norm_num)] at this
    rw [abs_le]; constructor <;> linarith

end MonopoleEquations.TubeLogWeightHeight
