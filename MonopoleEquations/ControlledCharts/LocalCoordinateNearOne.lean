import MonopoleEquations.ControlledCharts.TubeDepthHypotheses
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.TubeDepthComparison

lemma norm_lt_exp_neg_of_lt_neg_logNorm {z : ℂ} {s : ℝ} (h : s < -logNorm z) : ‖z‖ < Real.exp (-s) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [norm_zero]; positivity
  · unfold logNorm at h
    rw [← Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz)]; linarith

lemma exp_lt_norm_of_lt_logNorm {z : ℂ} {s : ℝ} (hs : 0 ≤ s) (h : s < logNorm z) : Real.exp s < ‖z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [logNorm] at h; linarith
  · rw [← Real.lt_log_iff_exp_lt (norm_pos_iff.2 hz)]; exact h

lemma ne_zero_of_lt_neg_logNorm {z : ℂ} {s : ℝ} (hs : 0 ≤ s) (h : s < -logNorm z) : z ≠ 0 := by
  rintro rfl; simp [logNorm] at h; linarith

lemma localCoordAtOne_two_add_div_two_sub {X : ℂ} (h : X ≠ 2) : localCoordAtOne ((2 + X) / (2 - X)) = X := by
  have h2 : (2 : ℂ) - X ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  unfold localCoordAtOne
  field_simp
  ring

lemma localCoordAtOne_mul_add_one {w : ℂ} (hw : w + 1 ≠ 0) : localCoordAtOne w * (w + 1) = 2 * (w - 1) := by
  unfold localCoordAtOne; field_simp

lemma norm_localCoordAtOne (w : ℂ) : ‖localCoordAtOne w‖ = 2 * ‖w - 1‖ / ‖w + 1‖ := by
  unfold localCoordAtOne; rw [norm_div, norm_mul]; norm_num

lemma norm_sub_one_le_two_mul_norm_localCoordAtOne {w : ℂ} (hX : ‖localCoordAtOne w‖ ≤ 1) (hw : w + 1 ≠ 0) : ‖w - 1‖ ≤ 2 * ‖localCoordAtOne w‖ := by
  have e := congrArg norm (localCoordAtOne_mul_add_one hw)
  rw [norm_mul, norm_mul] at e
  have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h2] at e
  have t : ‖w + 1‖ ≤ ‖w - 1‖ + 2 := by
    calc ‖w + 1‖ = ‖(w - 1) + 2‖ := by ring_nf
      _ ≤ ‖w - 1‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [h2]
  have a0 := norm_nonneg (w - 1)
  have x0 := norm_nonneg (localCoordAtOne w)
  nlinarith [mul_le_mul_of_nonneg_left t x0, mul_nonneg a0 (sub_nonneg.2 hX)]

lemma one_le_norm_localCoordAtOne_of_three_le_norm {f : ℂ} (h : 3 ≤ ‖f‖) : 1 ≤ ‖localCoordAtOne f‖ := by
  rw [norm_localCoordAtOne]
  have h1 : ‖f‖ - 1 ≤ ‖f - 1‖ := by
    have := norm_sub_norm_le f 1; simp at this; linarith
  have h2 : ‖f + 1‖ ≤ ‖f‖ + 1 := by
    have := norm_add_le f 1; simpa using this
  have h3 : 0 < ‖f + 1‖ := by
    have := norm_sub_norm_le f (-1); simp at this; linarith
  rw [le_div_iff₀ h3]; linarith

lemma half_le_norm_localCoordAtOne_of_norm_le_half {f : ℂ} (h : ‖f‖ ≤ 1 / 2) : 1 / 2 ≤ ‖localCoordAtOne f‖ := by
  rw [norm_localCoordAtOne]
  have h1 : 1 - ‖f‖ ≤ ‖f - 1‖ := by
    have := norm_sub_norm_le 1 f; rw [norm_sub_rev] at this; simp at this; linarith
  have h2 : ‖f + 1‖ ≤ ‖f‖ + 1 := by
    have := norm_add_le f 1; simpa using this
  have h3 : 0 < ‖f + 1‖ := by
    have := norm_sub_norm_le 1 (-f); simp at this; rw [add_comm]; linarith
  rw [le_div_iff₀ h3]; linarith

lemma cutoffNearOne_mem_Icc (k : Parameters) (w : ℂ) : 0 ≤ k.cutoffNearOne w ∧ k.cutoffNearOne w ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma cutoffNearOne_eq_one_of_norm_sub_one_le {k : Parameters} (_hc : 0 < k.cutoffRadius) {w : ℂ} (h : ‖w - 1‖ ≤ k.cutoffRadius) : k.cutoffNearOne w = 1 := by
  unfold Parameters.cutoffNearOne smoothCutoff
  apply smoothStep_of_one_le
  rw [Complex.normSq_eq_norm_sq]
  have : ‖w - 1‖ ^ 2 / k.cutoffRadius ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [norm_nonneg (w - 1)]
  linarith

lemma min_le_interpolatedNorm {k : Parameters} (hc : 0 < k.cutoffRadius) (w : ℂ) : min ‖localCoordAtOne w‖ k.cutoffRadius ≤ k.interpolatedNorm w := by
  unfold Parameters.interpolatedNorm
  obtain ⟨h0, h1⟩ := cutoffNearOne_mem_Icc k w
  have := min_le_left ‖localCoordAtOne w‖ k.cutoffRadius; have := min_le_right ‖localCoordAtOne w‖ k.cutoffRadius
  nlinarith

lemma interpolatedNorm_eq_norm_localCoordAtOne {k : Parameters} (hc : 0 < k.cutoffRadius) {w : ℂ} (h : ‖w - 1‖ ≤ k.cutoffRadius) : k.interpolatedNorm w = ‖localCoordAtOne w‖ := by
  rw [Parameters.interpolatedNorm, cutoffNearOne_eq_one_of_norm_sub_one_le hc h]; ring

lemma interpolatedNorm_le_one {k : Parameters} (hc0 : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 1000) (w : ℂ) : k.interpolatedNorm w ≤ 1 := by
  obtain ⟨h0, h1⟩ := cutoffNearOne_mem_Icc k w
  by_cases ht : ‖w - 1‖ < 2 * k.cutoffRadius
  · have hp : 1 ≤ ‖w + 1‖ := by
      have := norm_sub_le (w + 1) (w - 1)
      have e : (w + 1) - (w - 1) = 2 := by ring
      rw [e] at this; norm_num at this; linarith
    have hX : ‖localCoordAtOne w‖ ≤ 1 := by
      rw [norm_localCoordAtOne, div_le_one (by linarith)]; linarith
    unfold Parameters.interpolatedNorm; nlinarith
  · have : k.cutoffNearOne w = 0 := by
      unfold Parameters.cutoffNearOne smoothCutoff
      apply smoothStep_of_nonpos
      rw [Complex.normSq_eq_norm_sq]
      have : 2 ≤ ‖w - 1‖ ^ 2 / k.cutoffRadius ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; have := not_lt.1 ht; nlinarith
      linarith
    unfold Parameters.interpolatedNorm; rw [this]; linarith

end MonopoleEquations.TubeDepthComparison
