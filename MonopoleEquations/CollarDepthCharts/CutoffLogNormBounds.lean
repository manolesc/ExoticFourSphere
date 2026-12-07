import MonopoleEquations.CollarDepthCharts.SmoothRampAndLocalCoordinate
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient Complex MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.PiecewiseDepth

theorem norm_sub_one_le_of_norm_localCoordAtOne_le {w : ℂ} (hX : localCoordAtOne w ≠ 0) (hs : ‖localCoordAtOne w‖ ≤ 1 / 1000) :
    ‖w - 1‖ ≤ 1 / 100 ∧ w ≠ 0 ∧ w ≠ 1 ∧ logNorm w ≤ 1 := by
  have hw1 : w + 1 ≠ 0 := by
    intro h; apply hX; unfold localCoordAtOne; rw [h, div_zero]
  have hm := localCoordAtOne_mul_add_one w hw1
  have e : 2 * ‖w - 1‖ = ‖localCoordAtOne w‖ * ‖w + 1‖ := by
    have := congrArg norm hm; simp only [norm_mul] at this; norm_num at this; linarith
  have h3 : ‖w + 1‖ ≤ ‖w - 1‖ + 2 := by
    calc ‖w + 1‖ = ‖(w - 1) + 2‖ := by ring_nf
      _ ≤ ‖w - 1‖ + ‖(2:ℂ)‖ := norm_add_le _ _
      _ = ‖w - 1‖ + 2 := by norm_num
  have hn := norm_nonneg (localCoordAtOne w)
  have ha := norm_nonneg (w - 1)
  have hb : ‖w - 1‖ ≤ 2 * ‖localCoordAtOne w‖ := by
    nlinarith [mul_le_mul_of_nonneg_left h3 hn, mul_le_mul_of_nonneg_right hs ha]
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · rintro rfl; norm_num at hb; linarith
  · rintro rfl; exact hX localCoordAtOne_one
  · have hw : ‖w‖ ≤ ‖w - 1‖ + 1 := by
      calc ‖w‖ = ‖(w - 1) + 1‖ := by ring_nf
        _ ≤ ‖w - 1‖ + ‖(1:ℂ)‖ := norm_add_le _ _
        _ = ‖w - 1‖ + 1 := by simp
    rcases eq_or_lt_of_le (norm_nonneg w) with h0 | h0
    · simp [logNorm, ← h0]
    · have := Real.log_le_sub_one_of_pos h0; unfold logNorm; linarith

theorem norm_localCoordAtOne_le {w : ℂ} (h : ‖w - 1‖ < 1) : ‖localCoordAtOne w‖ ≤ 2 * ‖w - 1‖ := by
  have h3 : ‖(2:ℂ)‖ ≤ ‖w + 1‖ + ‖w - 1‖ := by
    calc ‖(2:ℂ)‖ = ‖(w + 1) - (w - 1)‖ := by ring_nf
      _ ≤ ‖w + 1‖ + ‖w - 1‖ := norm_sub_le _ _
  have h2 : (1:ℝ) ≤ ‖w + 1‖ := by norm_num at h3; linarith
  unfold localCoordAtOne; rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
  norm_num
  nlinarith [norm_nonneg (w - 1)]

theorem cutoffOneSub_eq_neg_localCoordAtOne {g : GluingData} (hP : g.CutoffProfileProperties) {w : ℂ} (hX : localCoordAtOne w ≠ 0) (hs : ‖localCoordAtOne w‖ ≤ 1 / 1000) :
    cutoffOneSubAtThreePoints w = -localCoordAtOne w :=
  hP.cutoffOneSub_eq_neg_localCoordAtOne w (by unfold cutoffRadius; exact (norm_sub_one_le_of_norm_localCoordAtOne_le hX hs).1)

theorem logNorm_cutoffOneSub_sub_smoothRamp_le {g : GluingData} (hP : g.CutoffProfileProperties) {a : ℝ} (ha : 0 ≤ a) {w : ℂ} (hw : w ≠ 0) (hw1 : w ≠ 1) :
    logNorm (cutoffOneSubAtThreePoints w) - smoothRamp a (2 * logNorm w) / 2 ≤ Real.log 4 + (a + 1) / 2 := by
  have hs := (hP.norm_cutoffOneSub_comparable w hw).2
  have hpos : 0 < ‖cutoffOneSubAtThreePoints w‖ := norm_pos_iff.2 (hP.cutoffOneSub_ne_zero w hw hw1)
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 hw
  have h1w : ‖1 - w‖ ≤ 1 + ‖w‖ := by
    calc ‖1 - w‖ ≤ ‖(1:ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ = 1 + ‖w‖ := by simp
  have ht := sub_le_smoothRamp (s := 2 * logNorm w) ha
  have ht0 := smoothRamp_nonneg (s := 2 * logNorm w) ha
  simp only [logNorm] at ht ht0 ⊢
  rcases le_or_gt ‖w‖ 1 with h | h
  · have : Real.log ‖cutoffOneSubAtThreePoints w‖ ≤ Real.log 4 := Real.log_le_log hpos (by linarith)
    linarith
  · have : Real.log ‖cutoffOneSubAtThreePoints w‖ ≤ Real.log 4 + Real.log ‖w‖ := by
      rw [← Real.log_mul (by norm_num) hwpos.ne']
      exact Real.log_le_log hpos (by linarith)
    linarith

theorem le_logNorm_cutoffOneSub {g : GluingData} (hP : g.CutoffProfileProperties) {b : ℝ} (hb : 0 ≤ b) {w : ℂ} (hw : w ≠ 0) (hw1 : w ≠ 1)
    (hX : -b < logNorm (localCoordAtOne w)) : -b - Real.log 4 ≤ logNorm (cutoffOneSubAtThreePoints w) := by
  have hs := (hP.norm_cutoffOneSub_comparable w hw).1
  have hpos : 0 < ‖cutoffOneSubAtThreePoints w‖ := norm_pos_iff.2 (hP.cutoffOneSub_ne_zero w hw hw1)
  have h4 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have h2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e : ‖1 - w‖ = ‖w - 1‖ := norm_sub_rev _ _
  rcases le_or_gt 1 ‖w - 1‖ with h | h
  · have : Real.log (1 / 2) ≤ logNorm (cutoffOneSubAtThreePoints w) := Real.log_le_log (by norm_num) (by linarith)
    have h2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
    linarith
  · have hw1' : w + 1 ≠ 0 := by
      intro h'
      have : w = -1 := by linear_combination h'
      subst this; norm_num at h
    have hXn := norm_localCoordAtOne_le h
    have hXp : 0 < ‖localCoordAtOne w‖ := norm_pos_iff.2 (localCoordAtOne_ne_zero hw1 hw1')
    have : Real.log (‖localCoordAtOne w‖ / 4) ≤ logNorm (cutoffOneSubAtThreePoints w) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_div hXp.ne' (by norm_num)] at this
    have : logNorm (localCoordAtOne w) = Real.log ‖localCoordAtOne w‖ := rfl
    linarith

end MonopoleEquations.PiecewiseDepth
