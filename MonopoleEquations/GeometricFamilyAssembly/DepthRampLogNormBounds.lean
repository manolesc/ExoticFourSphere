import MonopoleEquations.GeometricFamilyAssembly.TubeLogWeight
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.GluedDepthEstimates
open MonopoleEquations.BubbleGluing

variable {c : ConstantChoice} {g : GluingData}

theorem depth_pos (h : ConstantGluingHypotheses c g) : 0 < g.depth := by linarith [h.hundredThousand_le_depth]

theorem depthThreshold_pos (h : ConstantGluingHypotheses c g) : 0 < depthThreshold c.parameters := by
  have h1 := h.cutoffProfileProperties.tubeRadius_bounds
  rw [h.params_eq] at h1
  obtain ⟨-, hc0, hc1, -⟩ := h1
  unfold depthThreshold
  have : 0 < Real.log (10 / c.parameters.cutoffRadius) := Real.log_pos (by rw [lt_div_iff₀ hc0]; linarith)
  linarith

theorem sub_five_le_smoothRamp (h : ConstantGluingHypotheses c g) (s : ℝ) : s - 5 ≤ smoothRampFromFour s := by
  by_cases hs : 5 ≤ s
  · rw [h.cutoffProfileProperties.smoothRamp_eq_self_of_le s hs]; linarith
  · linarith [(h.cutoffProfileProperties.smoothRamp_nonneg_and_le_max s).1]

theorem smoothRamp_le_of_le_of_nonneg (h : ConstantGluingHypotheses c g) (s B : ℝ) (hs : s ≤ B) (hB : 0 ≤ B) : smoothRampFromFour s ≤ B :=
  le_trans (h.cutoffProfileProperties.smoothRamp_nonneg_and_le_max s).2 (max_le hs hB)

theorem smoothRamp_le_of_le (a s B : ℝ) (hs : s ≤ B) (hB : 0 ≤ B) : smoothRamp a s ≤ B :=
  le_trans (smoothRamp_le_max_zero a s) (max_le hs hB)

theorem logNorm_sub_one_le (w : ℂ) : logNorm (w - 1) ≤ max (logNorm w) 0 + Real.log 2 := by
  by_cases h0 : w - 1 = 0
  · rw [h0]; simp [logNorm]; positivity
  have hm : ‖w - 1‖ ≤ 2 * max 1 ‖w‖ := by
    calc ‖w - 1‖ ≤ ‖w‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 2 * max 1 ‖w‖ := by simp; linarith [le_max_left 1 ‖w‖, le_max_right 1 ‖w‖]
  have := Real.log_le_log (norm_pos_iff.mpr h0) hm
  rw [Real.log_mul (by norm_num) (by positivity)] at this
  have hmx : Real.log (max 1 ‖w‖) = max (logNorm w) 0 := by
    by_cases h : ‖w‖ ≤ 1
    · rw [max_eq_left h, Real.log_one, max_eq_right]
      exact Real.log_nonpos (norm_nonneg _) h
    · push Not at h
      rw [max_eq_right h.le, max_eq_left]; rfl
      exact (Real.log_pos h).le
  rw [hmx] at this; show Real.log ‖w - 1‖ ≤ _; linarith

theorem logNorm_one_sub (w : ℂ) : logNorm (1 - w) = logNorm (w - 1) := by
  unfold logNorm; rw [← norm_neg]; ring_nf

theorem le_logNorm_sub_one (w : ℂ) (hw : w ≠ 1) : min 0 (logNorm (localCoordAtOne w)) - Real.log 2 ≤ logNorm (w - 1) := by
  have h0 : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  by_cases h1 : 1 ≤ ‖w - 1‖
  · have : 0 ≤ logNorm (w - 1) := Real.log_nonneg h1
    have := min_le_left 0 (logNorm (localCoordAtOne w)); have := Real.log_pos (by norm_num : (1:ℝ) < 2); linarith
  push Not at h1
  have hp : 1 < ‖w + 1‖ := by
    have : ‖(2 : ℂ)‖ ≤ ‖w + 1‖ + ‖w - 1‖ := by
      calc ‖(2 : ℂ)‖ = ‖(w + 1) - (w - 1)‖ := by ring_nf
        _ ≤ ‖w + 1‖ + ‖w - 1‖ := norm_sub_le _ _
    simp at this; linarith
  have hX : ‖localCoordAtOne w‖ ≤ 2 * ‖w - 1‖ := by
    simp only [localCoordAtOne, norm_div, norm_mul]
    rw [div_le_iff₀ (by linarith)]
    simp; nlinarith [norm_nonneg (w - 1)]
  by_cases hX0 : localCoordAtOne w = 0
  · rw [hX0]; simp [logNorm]
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    have : Real.log ‖w - 1‖ ≥ Real.log ‖w - 1‖ := le_refl _
    exfalso
    simp only [localCoordAtOne, div_eq_zero_iff, mul_eq_zero] at hX0
    rcases hX0 with (h | h) | h
    · norm_num at h
    · exact h0 h
    · have : ‖w + 1‖ = 0 := by rw [h]; simp
      linarith
  have := Real.log_le_log (norm_pos_iff.mpr hX0) hX
  rw [Real.log_mul (by norm_num) (norm_ne_zero_iff.mpr h0)] at this
  have := min_le_right 0 (logNorm (localCoordAtOne w))
  unfold logNorm at *; linarith

theorem le_logNorm_one_sub (w : ℂ) (hw : w ≠ 1) :
    max (logNorm w) 0 + min 0 (logNorm (localCoordAtOne w)) ≤ logNorm (1 - w) + Real.log 4 := by
  have l2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have l4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [logNorm_one_sub]
  have h0 : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  have hmin := min_le_left 0 (logNorm (localCoordAtOne w))
  by_cases h2 : 2 ≤ ‖w‖
  · have hw0 : w ≠ 0 := by intro h; rw [h] at h2; simp at h2; linarith
    have hlw : Real.log 2 ≤ logNorm w := Real.log_le_log (by norm_num) h2
    have hn : ‖w‖ / 2 ≤ ‖w - 1‖ := by
      have : ‖w‖ ≤ ‖w - 1‖ + ‖(1:ℂ)‖ := by
        calc ‖w‖ = ‖(w - 1) + 1‖ := by ring_nf
          _ ≤ _ := norm_add_le _ _
      simp at this; linarith
    have := Real.log_le_log (by positivity) hn
    rw [Real.log_div (by positivity) (by norm_num)] at this
    rw [max_eq_left (by linarith)]
    unfold logNorm at *; linarith
  push Not at h2
  have hmx : max (logNorm w) 0 ≤ Real.log 2 := by
    apply max_le _ l2.le
    by_cases hw0 : w = 0
    · rw [hw0]; simp [logNorm]; exact l2.le
    exact Real.log_le_log (norm_pos_iff.mpr hw0) h2.le
  have := le_logNorm_sub_one w hw
  by_cases h1 : 1 ≤ ‖w - 1‖
  · have : 0 ≤ logNorm (w - 1) := Real.log_nonneg h1
    linarith
  · linarith

theorem logNorm_cutoffOneSub_near_logNorm_one_sub (h : ConstantGluingHypotheses c g) (w : ℂ) (h0 : w ≠ 0) (h1 : w ≠ 1) :
    logNorm (1 - w) - Real.log 2 ≤ logNorm (cutoffOneSubAtThreePoints w) ∧ logNorm (cutoffOneSubAtThreePoints w) ≤ logNorm (1 - w) + Real.log 2 := by
  obtain ⟨s1, s2⟩ := h.cutoffProfileProperties.norm_cutoffOneSub_comparable w h0
  have hne := h.cutoffProfileProperties.cutoffOneSub_ne_zero w h0 h1
  have h1w : (1 - w) ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hpos : 0 < ‖1 - w‖ := norm_pos_iff.mpr h1w
  constructor
  · have := Real.log_le_log (by positivity) s1
    rw [Real.log_div hpos.ne' (by norm_num)] at this
    unfold logNorm; linarith
  · have := Real.log_le_log (norm_pos_iff.mpr hne) s2
    rw [Real.log_mul (by norm_num) hpos.ne'] at this
    unfold logNorm; linarith

end MonopoleEquations.GluedDepthEstimates
