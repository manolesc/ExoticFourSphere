import MonopoleEquations.ControlledCharts.SmoothRampCompSmoothness
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LogNormDepthFunction
open MonopoleEquations.BubbleGluing

lemma one_le_depthThreshold {k : Parameters} (hc0 : 0 < k.cutoffRadius) (hc : k.cutoffRadius < 1 / 1000) : 1 ≤ depthThreshold k := by
  unfold depthThreshold
  have : 0 ≤ Real.log (10 / k.cutoffRadius) := Real.log_nonneg (by rw [le_div_iff₀ hc0]; linarith)
  linarith

lemma norm_pos_and_le_of_depthThreshold_le_neg_logNorm {k : Parameters} (hc0 : 0 < k.cutoffRadius) (hc : k.cutoffRadius < 1 / 1000) {g : ℂ} (h : depthThreshold k ≤ -logNorm g) :
    0 < ‖g‖ ∧ ‖g‖ ≤ 1 / 10000 := by
  have hs := one_le_depthThreshold hc0 hc
  have hg : ‖g‖ ≠ 0 := by
    intro h0; simp only [logNorm, h0, Real.log_zero] at h; linarith
  have hpos := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg)
  refine ⟨hpos, ?_⟩
  have hl : Real.log ‖g‖ ≤ Real.log (k.cutoffRadius / 10) := by
    rw [Real.log_div hc0.ne' (by norm_num)]
    unfold depthThreshold at h; unfold logNorm at h
    rw [Real.log_div (by norm_num) hc0.ne'] at h
    linarith
  have := (Real.log_le_log_iff hpos (by positivity)).1 hl
  linarith

lemma norm_le_of_norm_transitionAtZero_le {w : ℂ} (h0 : 0 < ‖transitionAtZero w‖) (h : ‖transitionAtZero w‖ ≤ 1 / 10000) : ‖w‖ ≤ 1 / 10 := by
  unfold transitionAtZero at h0 h
  rw [norm_div, norm_mul, norm_two] at h0 h
  rcases (norm_nonneg ((2 : ℂ) - w)).eq_or_lt with e | e
  · rw [← e, div_zero] at h0; exact absurd h0 (lt_irrefl 0)
  rw [div_le_iff₀ e] at h
  have : ‖(2 : ℂ) - w‖ ≤ 2 + ‖w‖ := (norm_sub_le _ _).trans (by rw [norm_two])
  linarith

lemma three_le_norm_of_norm_transitionAtInfinity_le {w : ℂ} (h0 : 0 < ‖transitionAtInfinity w‖) (h : ‖transitionAtInfinity w‖ ≤ 1 / 10000) : 3 ≤ ‖w‖ := by
  unfold transitionAtInfinity at h0 h
  rw [norm_div, norm_two] at h0 h
  rcases (norm_nonneg (2 * w - 1)).eq_or_lt with e | e
  · rw [← e, div_zero] at h0; exact absurd h0 (lt_irrefl 0)
  rw [div_le_iff₀ e] at h
  have : ‖2 * w - 1‖ ≤ 2 * ‖w‖ + 1 := (norm_sub_le _ _).trans (by rw [norm_mul, norm_two, norm_one])
  linarith

lemma norm_sub_one_le_of_norm_localCoordAtOne_le {w : ℂ} (h0 : 0 < ‖localCoordAtOne w‖) (h : ‖localCoordAtOne w‖ ≤ 1 / 10000) : ‖w - 1‖ ≤ 1 / 10 := by
  unfold localCoordAtOne at h0 h
  rw [norm_div, norm_mul, norm_two] at h0 h
  rcases (norm_nonneg (w + 1)).eq_or_lt with e | e
  · rw [← e, div_zero] at h0; exact absurd h0 (lt_irrefl 0)
  rw [div_le_iff₀ e] at h
  have : ‖w + 1‖ ≤ ‖w - 1‖ + 2 := by
    rw [show w + 1 = (w - 1) + 2 by ring]; exact (norm_add_le _ _).trans (by rw [norm_two])
  linarith

lemma logNorm_bounds_of_norm_le {w : ℂ} (h : ‖w‖ ≤ 1 / 10) : 0 ≤ logNorm (transitionAtInfinity w) ∧ 0 ≤ logNorm (localCoordAtOne w) ∧ logNorm w ≤ 0 := by
  refine ⟨logNorm_div_nonneg ?_, logNorm_div_nonneg ?_, Real.log_nonpos (norm_nonneg _) (by linarith)⟩
  · have : ‖2 * w - 1‖ ≤ 2 * ‖w‖ + 1 := (norm_sub_le _ _).trans (by rw [norm_mul, norm_two, norm_one])
    rw [norm_two]; linarith
  · have h1 : ‖w + 1‖ ≤ ‖w‖ + 1 := (norm_add_le _ _).trans (by rw [norm_one])
    have h2 := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one, norm_sub_rev] at h2
    rw [norm_mul, norm_two]; linarith

lemma logNorm_nonneg_of_three_le_norm {w : ℂ} (h : 3 ≤ ‖w‖) : 0 ≤ logNorm (transitionAtZero w) ∧ 0 ≤ logNorm (localCoordAtOne w) ∧ 0 ≤ logNorm w := by
  refine ⟨logNorm_div_nonneg ?_, logNorm_div_nonneg ?_, Real.log_nonneg (by linarith)⟩
  · have : ‖(2 : ℂ) - w‖ ≤ 2 + ‖w‖ := (norm_sub_le _ _).trans (by rw [norm_two])
    rw [norm_mul, norm_two]; linarith
  · have h1 : ‖w + 1‖ ≤ ‖w‖ + 1 := (norm_add_le _ _).trans (by rw [norm_one])
    have h2 := norm_sub_norm_le w 1
    rw [norm_one] at h2
    rw [norm_mul, norm_two]; linarith

lemma logNorm_bounds_of_norm_sub_one_le {w : ℂ} (h : ‖w - 1‖ ≤ 1 / 10) :
    0 ≤ logNorm (transitionAtZero w) ∧ 0 ≤ logNorm (transitionAtInfinity w) ∧ logNorm w ≤ 1 ∧ -logNorm w ≤ 1 := by
  have h1 : ‖w‖ ≤ ‖w - 1‖ + 1 := by
    rw [show w = (w - 1) + 1 by ring]; simp only [add_sub_cancel_right]; exact (norm_add_le _ _).trans (by rw [norm_one])
  have h2 := norm_sub_norm_le (1 : ℂ) w
  rw [norm_one, norm_sub_rev] at h2
  have hw : 0 < ‖w‖ := by linarith
  refine ⟨logNorm_div_nonneg ?_, logNorm_div_nonneg ?_, ?_, ?_⟩
  · have : ‖(2 : ℂ) - w‖ ≤ 1 + ‖w - 1‖ := by
      rw [show (2 : ℂ) - w = 1 - (w - 1) by ring]; exact (norm_sub_le _ _).trans (by rw [norm_one])
    rw [norm_mul, norm_two]; linarith
  · have : ‖2 * w - 1‖ ≤ 2 * ‖w - 1‖ + 1 := by
      rw [show 2 * w - 1 = 2 * (w - 1) + 1 by ring]
      exact (norm_add_le _ _).trans (by rw [norm_mul, norm_two, norm_one])
    rw [norm_two]; linarith
  · have := Real.log_le_sub_one_of_pos hw
    unfold logNorm; linarith
  · have := Real.one_sub_inv_le_log_of_pos hw
    have : ‖w‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ hw (by norm_num)]; linarith
    unfold logNorm; linarith

lemma logNorm_sq (w : ℂ) : logNorm (w ^ 2) = 2 * logNorm w := by simp [logNorm, norm_pow, Real.log_pow]
lemma logNorm_inv_sq (w : ℂ) : logNorm ((w ^ 2)⁻¹) = -(2 * logNorm w) := by
  simp [logNorm, norm_pow, Real.log_pow, Real.log_inv]

lemma vertical_endDepth_le_two_of_depthThreshold_le {k : Parameters} (hc0 : 0 < k.cutoffRadius) (hc : k.cutoffRadius < 1 / 1000) (w : ℂ) (j j' : Fin 3) (hj : j ≠ j')
    (h : depthThreshold k ≤ ![-logNorm (transitionAtZero w), -logNorm (transitionAtInfinity w), -logNorm (localCoordAtOne w)] j) :
    ![-logNorm (transitionAtZero w), -logNorm (transitionAtInfinity w), -logNorm (localCoordAtOne w)] j' ≤ 2 := by
  fin_cases j
  · have h' : depthThreshold k ≤ -logNorm (transitionAtZero w) := by simpa using h
    have hs := norm_pos_and_le_of_depthThreshold_le_neg_logNorm hc0 hc h'
    have hl := logNorm_bounds_of_norm_le (norm_le_of_norm_transitionAtZero_le hs.1 hs.2)
    fin_cases j' <;> simp at hj ⊢ <;> linarith [hl.1, hl.2.1]
  · have h' : depthThreshold k ≤ -logNorm (transitionAtInfinity w) := by simpa using h
    have hs := norm_pos_and_le_of_depthThreshold_le_neg_logNorm hc0 hc h'
    have hl := logNorm_nonneg_of_three_le_norm (three_le_norm_of_norm_transitionAtInfinity_le hs.1 hs.2)
    fin_cases j' <;> simp at hj ⊢ <;> linarith [hl.1, hl.2.1]
  · have h' : depthThreshold k ≤ -logNorm (localCoordAtOne w) := by simpa using h
    have hs := norm_pos_and_le_of_depthThreshold_le_neg_logNorm hc0 hc h'
    have hl := logNorm_bounds_of_norm_sub_one_le (norm_sub_one_le_of_norm_localCoordAtOne_le hs.1 hs.2)
    fin_cases j' <;> simp at hj ⊢ <;> linarith [hl.1, hl.2.1]

lemma horizontal_endDepth_le_two_of_depthThreshold_le {k : Parameters} (hc0 : 0 < k.cutoffRadius) (hc : k.cutoffRadius < 1 / 1000) (w : ℂ) (j j' : Fin 3) (hj : j ≠ j')
    (h : depthThreshold k ≤ ![-2 * logNorm w, 2 * logNorm w, -logNorm (localCoordAtOne w)] j) :
    ![-2 * logNorm w, 2 * logNorm w, -logNorm (localCoordAtOne w)] j' ≤ 2 := by
  fin_cases j
  · have h' : depthThreshold k ≤ -logNorm (w ^ 2) := by rw [logNorm_sq]; simpa using h
    have hs := norm_pos_and_le_of_depthThreshold_le_neg_logNorm hc0 hc h'
    rw [norm_pow] at hs
    have hw : ‖w‖ ≤ 1 / 10 := by nlinarith [norm_nonneg w]
    have hl := logNorm_bounds_of_norm_le hw
    fin_cases j' <;> simp at hj ⊢ <;> linarith [hl.1, hl.2.1, hl.2.2]
  · have h' : depthThreshold k ≤ -logNorm ((w ^ 2)⁻¹) := by rw [logNorm_inv_sq]; simpa using h
    have hs := norm_pos_and_le_of_depthThreshold_le_neg_logNorm hc0 hc h'
    rw [norm_inv, norm_pow] at hs
    have hp : 0 < ‖w‖ ^ 2 := by
      rcases (sq_nonneg ‖w‖).eq_or_lt with e | e
      · rw [← e, inv_zero] at hs; exact absurd hs.1 (lt_irrefl 0)
      · exact e
    have h3 : 10000 ≤ ‖w‖ ^ 2 := by
      have := hs.2; rw [inv_le_comm₀ hp (by norm_num)] at this; linarith
    have hw : 3 ≤ ‖w‖ := by nlinarith [norm_nonneg w]
    have hl := logNorm_nonneg_of_three_le_norm hw
    fin_cases j' <;> simp at hj ⊢ <;> linarith [hl.1, hl.2.1, hl.2.2]
  · have h' : depthThreshold k ≤ -logNorm (localCoordAtOne w) := by simpa using h
    have hs := norm_pos_and_le_of_depthThreshold_le_neg_logNorm hc0 hc h'
    have hl := logNorm_bounds_of_norm_sub_one_le (norm_sub_one_le_of_norm_localCoordAtOne_le hs.1 hs.2)
    fin_cases j' <;> simp at hj ⊢ <;> linarith [hl.1, hl.2.1, hl.2.2.1, hl.2.2.2]

end MonopoleEquations.LogNormDepthFunction
