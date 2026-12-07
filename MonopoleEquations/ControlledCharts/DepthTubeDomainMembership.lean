import MonopoleEquations.ControlledCharts.EndDepthThresholdBounds
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LogNormDepthFunction
open MonopoleEquations.BubbleGluing

lemma cutoffNearOne_nonneg_and_le_one (k : Parameters) (w : ℂ) : 0 ≤ k.cutoffNearOne w ∧ k.cutoffNearOne w ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma cutoffNearOne_eq_one_of_norm_sub_one_le {k : Parameters} (hc0 : 0 < k.cutoffRadius) {w : ℂ} (h : ‖w - 1‖ ≤ k.cutoffRadius) : k.cutoffNearOne w = 1 := by
  unfold Parameters.cutoffNearOne smoothCutoff
  apply Real.smoothTransition.one_of_one_le
  rw [Complex.normSq_eq_norm_sq]
  have : ‖w - 1‖ ^ 2 / k.cutoffRadius ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [norm_nonneg (w - 1)]
  linarith

lemma interpolatedNorm_eq_of_norm_sub_one_le {k : Parameters} (hc0 : 0 < k.cutoffRadius) {w : ℂ} (h : ‖w - 1‖ ≤ k.cutoffRadius) : k.interpolatedNorm w = ‖localCoordAtOne w‖ := by
  unfold Parameters.interpolatedNorm; rw [cutoffNearOne_eq_one_of_norm_sub_one_le hc0 h]; ring

lemma half_cutoffRadius_le_interpolatedNorm_of_lt {k : Parameters} (hc0 : 0 < k.cutoffRadius) (hc : k.cutoffRadius < 1 / 1000) {w : ℂ} (h : k.cutoffRadius < ‖w - 1‖) :
    k.cutoffRadius / 2 ≤ k.interpolatedNorm w := by
  have hm := cutoffNearOne_nonneg_and_le_one k w
  unfold Parameters.interpolatedNorm
  by_cases hχ : k.cutoffNearOne w = 0
  · rw [hχ]; linarith
  · have ht : Complex.normSq (w - 1) / k.cutoffRadius ^ 2 < 2 := by
      by_contra hn; push_neg at hn; apply hχ; unfold Parameters.cutoffNearOne smoothCutoff
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [Complex.normSq_eq_norm_sq, div_lt_iff₀ (by positivity)] at ht
    have h2 : ‖w - 1‖ < 2 * k.cutoffRadius := by nlinarith [norm_nonneg (w - 1)]
    have h3 : ‖w + 1‖ ≤ ‖w - 1‖ + 2 := by
      rw [show w + 1 = (w - 1) + 2 by ring]; exact (norm_add_le _ _).trans (by rw [norm_two])
    have h4 : 0 < ‖w + 1‖ := by
      have := norm_sub_le (w + 1) (w - 1)
      rw [show w + 1 - (w - 1) = 2 by ring, norm_two] at this; linarith
    have hX : k.cutoffRadius / 2 ≤ ‖localCoordAtOne w‖ := by
      unfold localCoordAtOne; rw [norm_div, norm_mul, norm_two, le_div_iff₀ h4]; nlinarith
    nlinarith [mul_nonneg hm.1 (sub_nonneg.2 hX), mul_nonneg (sub_nonneg.2 hm.2) hc0.le]

lemma mem_verticalTubeDomain_and_norm_div_le_of_depth {k : Parameters} (hc0 : 0 < k.cutoffRadius) (hc : k.cutoffRadius < 1 / 1000) {s1 : ℝ}
    (hs : 2 + depthThreshold k - 2 * Real.log (tubeRadius k / 2) ≤ s1)
    (hs' : 1 - 2 * Real.log (tubeRadius k / 2) - Real.log (k.cutoffRadius / 2) ≤ s1)
    (p : ComplexTwoSpace) (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) (h3 : p.2 ≠ 1)
    (hr : s1 - 1 ≤ 2 * (-logNorm p.1 + -smoothRamp (depthThreshold k) (-logNorm (localCoordAtOne p.2)) / 2)) :
    p ∈ verticalTubeDomain k ∧ ‖p.1‖ / Real.sqrt (k.interpolatedNorm p.2) ≤ tubeRadius k / 2 := by
  have hdel : 0 < tubeRadius k := Real.exp_pos _
  have hd : 0 < tubeRadius k / 2 := by positivity
  have hs0 := one_le_depthThreshold hc0 hc
  have hx : 0 < ‖p.1‖ := norm_pos_iff.2 h1
  obtain ⟨q, hq0, hqL, hlog⟩ : ∃ q, 0 < q ∧ q ≤ k.interpolatedNorm p.2 ∧
      2 * logNorm p.1 ≤ 2 * Real.log (tubeRadius k / 2) + Real.log q := by
    by_cases hn : ‖p.2 - 1‖ ≤ k.cutoffRadius
    · have hp1 : p.2 + 1 ≠ 0 := by
        intro e
        have : ‖p.2 - 1‖ = 2 := by rw [show p.2 - 1 = -2 by linear_combination e]; simp
        linarith
      have hX : localCoordAtOne p.2 ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.2 h3)) hp1
      refine ⟨‖localCoordAtOne p.2‖, norm_pos_iff.2 hX, (interpolatedNorm_eq_of_norm_sub_one_le hc0 hn).ge, ?_⟩
      have := sub_sub_one_le_smoothRamp (s := -logNorm (localCoordAtOne p.2)) (by linarith : (0 : ℝ) ≤ depthThreshold k)
      have e : logNorm (localCoordAtOne p.2) = Real.log ‖localCoordAtOne p.2‖ := rfl
      linarith
    · push_neg at hn
      refine ⟨k.cutoffRadius / 2, by positivity, half_cutoffRadius_le_interpolatedNorm_of_lt hc0 hc hn, ?_⟩
      have := smoothRamp_nonneg (s := -logNorm (localCoordAtOne p.2)) (by linarith : (0 : ℝ) ≤ depthThreshold k)
      linarith
  have hL : 0 < k.interpolatedNorm p.2 := lt_of_lt_of_le hq0 hqL
  have e1 : Real.exp (2 * logNorm p.1) = ‖p.1‖ ^ 2 := by
    rw [logNorm, show 2 * Real.log ‖p.1‖ = Real.log ‖p.1‖ + Real.log ‖p.1‖ by ring, Real.exp_add,
      Real.exp_log hx]; ring
  have e2 : Real.exp (2 * Real.log (tubeRadius k / 2) + Real.log q) = (tubeRadius k / 2) ^ 2 * q := by
    rw [show 2 * Real.log (tubeRadius k / 2) + Real.log q =
      Real.log (tubeRadius k / 2) + Real.log (tubeRadius k / 2) + Real.log q by ring, Real.exp_add, Real.exp_add,
      Real.exp_log hd, Real.exp_log hq0]; ring
  have hsq : ‖p.1‖ ^ 2 ≤ (tubeRadius k / 2) ^ 2 * k.interpolatedNorm p.2 := by
    have := Real.exp_le_exp.2 hlog; rw [e1, e2] at this
    exact this.trans (mul_le_mul_of_nonneg_left hqL (sq_nonneg _))
  have hs2 : Real.sqrt (k.interpolatedNorm p.2) ^ 2 = k.interpolatedNorm p.2 := Real.sq_sqrt hL.le
  have hsp : 0 < Real.sqrt (k.interpolatedNorm p.2) := Real.sqrt_pos.2 hL
  have hle : ‖p.1‖ ≤ tubeRadius k / 2 * Real.sqrt (k.interpolatedNorm p.2) := by
    by_contra hn; push_neg at hn
    have h0 : 0 ≤ tubeRadius k / 2 * Real.sqrt (k.interpolatedNorm p.2) := by positivity
    nlinarith [mul_lt_mul'' hn hn h0 h0]
  refine ⟨⟨h1, ?_, h2, h3⟩, ?_⟩
  · nlinarith
  · rw [div_le_iff₀ hsp]; exact hle

lemma mem_horizontalTubeDomain_and_norm_mul_le_of_depth {k : Parameters} (hc0 : 0 < k.cutoffRadius) (hc : k.cutoffRadius < 1 / 1000) {s1 : ℝ}
    (hs : 1 - Real.log (tubeRadius k / 2) + (depthThreshold k + 1) / 2 ≤ s1)
    (p : ComplexTwoSpace) (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) (h3 : p.2 ≠ 1)
    (hr : s1 - 1 ≤ 1 * (-logNorm p.1 + -smoothRamp (depthThreshold k) (2 * logNorm p.2) / 2)) :
    p ∈ horizontalTubeDomain k ∧ ‖p.1‖ * max 1 ‖p.2‖ ≤ tubeRadius k / 2 := by
  have hdel : 0 < tubeRadius k := Real.exp_pos _
  have hd : 0 < tubeRadius k / 2 := by positivity
  have hs0 := one_le_depthThreshold hc0 hc
  have hx : 0 < ‖p.1‖ := norm_pos_iff.2 h1
  have hw : 0 < ‖p.2‖ := norm_pos_iff.2 h2
  have t0 := smoothRamp_nonneg (s := 2 * logNorm p.2) (by linarith : (0 : ℝ) ≤ depthThreshold k)
  have t1 := sub_sub_one_le_smoothRamp (s := 2 * logNorm p.2) (by linarith : (0 : ℝ) ≤ depthThreshold k)
  have e1 : logNorm p.1 = Real.log ‖p.1‖ := rfl
  have e2 : logNorm p.2 = Real.log ‖p.2‖ := rfl
  have a1 : Real.log ‖p.1‖ ≤ Real.log (tubeRadius k / 2) := by linarith
  have a2 : Real.log (‖p.1‖ * ‖p.2‖) ≤ Real.log (tubeRadius k / 2) := by
    rw [Real.log_mul hx.ne' hw.ne']; linarith
  have b1 := (Real.log_le_log_iff hx hd).1 a1
  have b2 := (Real.log_le_log_iff (mul_pos hx hw) hd).1 a2
  have hm : ‖p.1‖ * max 1 ‖p.2‖ ≤ tubeRadius k / 2 := by
    rw [mul_max_of_nonneg _ _ hx.le]; exact max_le (by simpa using b1) b2
  exact ⟨⟨h1, by linarith, h2, h3⟩, hm⟩

end MonopoleEquations.LogNormDepthFunction
