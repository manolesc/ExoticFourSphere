import MonopoleEquations.CuspNeckDensities.CollarChartDensity
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem smoothCutoff_eq_zero_of_two_le {s : ℝ} (h : 2 ≤ s) : smoothCutoff s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
theorem smoothCutoff_eq_one_of_le_one {s : ℝ} (h : s ≤ 1) : smoothCutoff s = 1 := Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoffOneSub_eq_neg_of_hundred_le_norm {w : ℂ} (hw : 100 ≤ ‖w‖) : cutoffOneSubAtThreePoints w = -w := by
  have hn : normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
  have hn1 : ‖w‖ - 1 ≤ ‖w - 1‖ := by
    have := norm_sub_norm_le w 1; simpa using this
  have hn2 : normSq (w - 1) = ‖w - 1‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have a1 : smoothCutoff (1 / (cutoffRadius ^ 2 * normSq w)) = 1 := smoothCutoff_eq_one_of_le_one (by
    rw [hn, cutoffRadius, div_le_one (by positivity)]; nlinarith)
  have a2 : smoothCutoff (normSq w / cutoffRadius ^ 2) = 0 := smoothCutoff_eq_zero_of_two_le (by
    rw [hn, cutoffRadius, le_div_iff₀ (by positivity)]; nlinarith)
  have a3 : smoothCutoff (normSq (w - 1) / cutoffRadius ^ 2) = 0 := smoothCutoff_eq_zero_of_two_le (by
    rw [hn2, cutoffRadius, le_div_iff₀ (by positivity)]; nlinarith)
  simp only [cutoffOneSubAtThreePoints, a1, a2, a3]; simp

theorem cutoffOneSub_eq_one_of_norm_le {w : ℂ} (h0 : w ≠ 0) (hw : ‖w‖ ≤ 1 / 100) : cutoffOneSubAtThreePoints w = 1 := by
  have hn : normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr h0
  have hn1 : 1 - ‖w‖ ≤ ‖w - 1‖ := by
    have := norm_sub_norm_le 1 w; rw [norm_sub_rev] at this; simpa using this
  have hn2 : normSq (w - 1) = ‖w - 1‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have a1 : smoothCutoff (1 / (cutoffRadius ^ 2 * normSq w)) = 0 := smoothCutoff_eq_zero_of_two_le (by
    rw [hn, cutoffRadius, le_div_iff₀ (by positivity)]; nlinarith)
  have a2 : smoothCutoff (normSq w / cutoffRadius ^ 2) = 1 := smoothCutoff_eq_one_of_le_one (by
    rw [hn, cutoffRadius, div_le_one (by positivity)]; nlinarith)
  have a3 : smoothCutoff (normSq (w - 1) / cutoffRadius ^ 2) = 0 := smoothCutoff_eq_zero_of_two_le (by
    rw [hn2, cutoffRadius, le_div_iff₀ (by positivity)]; nlinarith)
  simp only [cutoffOneSubAtThreePoints, a1, a2, a3]; simp

theorem rampedDepthCorrection_exp_eq_neg_re_of_le {s1 : ℝ} (W : ℂ) (h : s1 + 1 ≤ 2 * W.re) : rampedDepthCorrection s1 .horizontalDeck (exp W) = -W.re := by
  have hb : endDepth .horizontalDeck 1 (exp W) = 2 * W.re := by
    simp [endDepth, isVertical, logNorm, Complex.norm_exp]
  have hi : (if isVertical .horizontalDeck then (2 : Fin 3) else 1) = 1 := rfl
  simp only [rampedDepthCorrection, hi, hb, smoothRamp, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * W.re - s1 by linarith)]
  ring

theorem rampedDepthCorrection_exp_eq_zero_of_re_nonpos {s1 : ℝ} (hs : 0 ≤ s1) (W : ℂ) (h : W.re ≤ 0) : rampedDepthCorrection s1 .horizontalDeck (exp W) = 0 := by
  have hb : endDepth .horizontalDeck 1 (exp W) = 2 * W.re := by
    simp [endDepth, isVertical, logNorm, Complex.norm_exp]
  have hi : (if isVertical .horizontalDeck then (2 : Fin 3) else 1) = 1 := rfl
  simp only [rampedDepthCorrection, hi, hb, smoothRamp, Real.smoothTransition.zero_of_nonpos (show 2 * W.re - s1 ≤ 0 by linarith)]
  ring

theorem inv_unitVector_neg_exp (W : ℂ) : (unitVector (-exp W))⁻¹ = -(Real.exp W.re : ℂ) * exp (-W) := by
  simp only [unitVector, norm_neg, Complex.norm_exp]
  rw [inv_div, div_neg, div_eq_mul_inv, ← Complex.exp_neg]
  ring

end MonopoleEquations.NeckCollarCharts
