import MonopoleEquations.ControlledCharts.VerticalTubeDepthAtCorners
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.TubeDepthComparison

lemma sub_smoothRamp_nonneg_and_le {a s : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) : 0 ≤ s - smoothRamp a s ∧ s - smoothRamp a s ≤ a + 1 := by
  have l := smoothRamp_le_max (s := s) ha
  rw [max_eq_left hs] at l
  refine ⟨by linarith, ?_⟩
  rcases le_or_gt (a + 1) s with h | h
  · rw [smoothRamp_of_add_one_le h]; linarith
  · have := smoothRamp_nonneg (s := s) ha; linarith

lemma logNorm_sq (z : ℂ) : logNorm (z ^ 2) = 2 * logNorm z := by unfold logNorm; rw [norm_pow, Real.log_pow]; norm_num

section
variable {k : Parameters} {s1 : ℝ} (N : ConstantBounds k s1) {p : ComplexTwoSpace} (hp : p ∈ verticalTubeDomain k)
include N hp

lemma norm_fst_lt_one : ‖p.1‖ < 1 := by
  have hc := N.cutoffRadius_pos; have hc1 := N.cutoffRadius_lt; have hd := (tubeRadius_lt_and_lt_cutoffRadius N).1; have hd0 := N.tubeRadius_pos
  have hL := interpolatedNorm_le_one hc hc1 p.2
  have hs : Real.sqrt (k.interpolatedNorm p.2) ≤ 1 := Real.sqrt_le_one.mpr hL
  have := hp.2.1
  nlinarith [Real.sqrt_nonneg (k.interpolatedNorm p.2)]

lemma logNorm_fst_nonpos : logNorm p.1 ≤ 0 := by
  unfold logNorm; exact Real.log_nonpos (norm_nonneg _) (norm_fst_lt_one N hp).le

lemma horizontalTubeDepth_eq_of_isCornerInfinityZero {p' : ComplexTwoSpace} (hp' : p' ∈ horizontalTubeDomain k) (hR : IsCornerInfinityZero p' p) (a : ℝ) :
    horizontalTubeDepth a p' = -logNorm (transitionAtZero p.2) + (-2 * logNorm p.1 - smoothRamp a (-2 * logNorm p.1)) / 2 := by
  obtain ⟨h1, h2⟩ := hR
  have e1 : logNorm p.1 = -logNorm p'.2 := by rw [h1, logNorm_neg, logNorm_inv]
  have e2 : logNorm (transitionAtZero p.2) = logNorm p'.1 + logNorm p'.2 := by rw [h2, logNorm_neg, logNorm_mul hp'.1 hp'.2.2.1]
  unfold horizontalTubeDepth; rw [e2, e1]; ring_nf

lemma exists_mem_horizontalTubeDomain_isCornerInfinityZero (hb : s1 < -logNorm (transitionAtZero p.2)) : ∃ p' ∈ horizontalTubeDomain k, IsCornerInfinityZero p' p := by
  have hs8 := eight_le_of_constantBounds N
  have hv : transitionAtZero p.2 ≠ 0 := ne_zero_of_lt_neg_logNorm (by linarith) hb
  have hvn : ‖transitionAtZero p.2‖ < tubeRadius k :=
    lt_of_lt_of_le (norm_lt_exp_neg_of_lt_neg_logNorm hb) (le_trans (exp_neg_le_exp_neg_half N) (by nlinarith [(exp_neg_half_lt_tubeRadius_mul_and_sq N).1, N.tubeRadius_pos, N.cutoffRadius_lt, N.cutoffRadius_pos]))
  have h1 := norm_fst_lt_one N hp
  have hp0 : p.1 ≠ 0 := hp.1
  have hn : 0 < ‖p.1‖ := norm_pos_iff.2 hp0
  have hmax : max 1 ‖-p.1⁻¹‖ = ‖p.1‖⁻¹ := by
    rw [norm_neg, norm_inv]; exact max_eq_right (one_le_inv₀ hn |>.2 h1.le)
  refine ⟨(transitionAtZero p.2 * p.1, -p.1⁻¹), ⟨mul_ne_zero hv hp0, ?_, neg_ne_zero.2 (inv_ne_zero hp0), ?_⟩, ?_, ?_⟩
  · simp only; rw [hmax, norm_mul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]; exact hvn
  · intro h; simp only at h
    have : ‖p.1‖⁻¹ = 1 := by
      have := congrArg norm h; rwa [norm_neg, norm_inv, norm_one] at this
    rw [inv_eq_one] at this; linarith
  · simp
  · simp only; field_simp

lemma horizontalTubeDepth_eq_of_isCornerZeroInfinity {p' : ComplexTwoSpace} (hR : IsCornerZeroInfinity p' p) {a : ℝ} (ha : 0 ≤ a) : horizontalTubeDepth a p' = -logNorm (transitionAtInfinity p.2) := by
  obtain ⟨h1, h2⟩ := hR
  have := logNorm_fst_nonpos N hp
  unfold horizontalTubeDepth; rw [h1, h2, smoothRamp_of_le (by linarith)]; ring

lemma exists_mem_horizontalTubeDomain_isCornerZeroInfinity (hb : s1 < -logNorm (transitionAtInfinity p.2)) : ∃ p' ∈ horizontalTubeDomain k, IsCornerZeroInfinity p' p := by
  have hs8 := eight_le_of_constantBounds N
  have hv : transitionAtInfinity p.2 ≠ 0 := ne_zero_of_lt_neg_logNorm (by linarith) hb
  have hvn : ‖transitionAtInfinity p.2‖ < tubeRadius k :=
    lt_of_lt_of_le (norm_lt_exp_neg_of_lt_neg_logNorm hb) (le_trans (exp_neg_le_exp_neg_half N) (by nlinarith [(exp_neg_half_lt_tubeRadius_mul_and_sq N).1, N.tubeRadius_pos, N.cutoffRadius_lt, N.cutoffRadius_pos]))
  have h1 := norm_fst_lt_one N hp
  refine ⟨(transitionAtInfinity p.2, p.1), ⟨hv, ?_, hp.1, ?_⟩, rfl, rfl⟩
  · simp only; rw [max_eq_left h1.le, mul_one]; exact hvn
  · intro h; simp only at h; rw [h] at h1; simp at h1

lemma verticalTubeDepth_eq_of_isCornerIndexTwo {p' : ComplexTwoSpace} (hR : IsCornerIndexTwo k p p') (a : ℝ) :
    verticalTubeDepth a p' = -logNorm (localCoordAtOne p.2) + (-logNorm (localCoordAtOne p'.2) - smoothRamp a (-logNorm (localCoordAtOne p'.2))) ∧ 0 ≤ -logNorm (localCoordAtOne p'.2) := by
  obtain ⟨h1, h2, h3, h4⟩ := hR
  have hc1 := N.cutoffRadius_lt; have hc0 := N.cutoffRadius_pos
  have hw1 : p.2 + 1 ≠ 0 := by
    intro h; have : p.2 - 1 = -2 := by linear_combination h
    rw [this] at h1; norm_num at h1; linarith
  have hX : localCoordAtOne p.2 ≠ 0 := localCoordAtOne_ne_zero hp.2.2.2 hw1
  have hX' : localCoordAtOne p'.2 ≠ 0 := by
    intro h; rw [h, mul_zero] at h4; exact hp.1 (pow_eq_zero_iff two_ne_zero |>.1 h4.symm)
  have e : logNorm (localCoordAtOne p'.2) = 2 * logNorm p.1 - logNorm (localCoordAtOne p.2) := by
    have := congrArg logNorm h4; rw [logNorm_mul hX hX', logNorm_sq] at this; linarith
  refine ⟨by unfold verticalTubeDepth; rw [← h3, e]; ring, ?_⟩
  have hq : 1 ≤ ‖p'.2 + 1‖ := by
    have := norm_sub_le (p'.2 + 1) (p'.2 - 1)
    have e' : (p'.2 + 1) - (p'.2 - 1) = 2 := by ring
    rw [e'] at this; norm_num at this; linarith
  have hXn : ‖localCoordAtOne p'.2‖ ≤ 1 := by
    rw [norm_localCoordAtOne, div_le_one (by linarith)]; linarith
  have : logNorm (localCoordAtOne p'.2) ≤ 0 := by unfold logNorm; exact Real.log_nonpos (norm_nonneg _) hXn
  linarith

lemma exists_mem_verticalTubeDomain_isCornerIndexTwo (hb : s1 < -logNorm (localCoordAtOne p.2)) : ∃ p' ∈ verticalTubeDomain k, IsCornerIndexTwo k p p' := by
  have hs8 := eight_le_of_constantBounds N
  have hc := N.cutoffRadius_pos; have hc1 := N.cutoffRadius_lt; have hdl := tubeRadius_lt_and_lt_cutoffRadius N; have hd0 := N.tubeRadius_pos
  have hX0 : localCoordAtOne p.2 ≠ 0 := ne_zero_of_lt_neg_logNorm (by linarith) hb
  have hXn : ‖localCoordAtOne p.2‖ < tubeRadius k * k.cutoffRadius / 2 := lt_of_lt_of_le (norm_lt_exp_neg_of_lt_neg_logNorm hb) (le_trans (exp_neg_le_exp_neg_half N) (exp_neg_half_lt_tubeRadius_mul_and_sq N).1.le)
  have hXn2 : ‖localCoordAtOne p.2‖ < tubeRadius k ^ 2 := lt_of_lt_of_le (norm_lt_exp_neg_of_lt_neg_logNorm hb) (le_trans (exp_neg_le_exp_neg_half N) (exp_neg_half_lt_tubeRadius_mul_and_sq N).2.le)
  have hw1 : ‖p.2 - 1‖ < k.cutoffRadius := by
    have := norm_sub_one_le_two_mul_norm_localCoordAtOne (by nlinarith) (add_one_ne_zero_of_localCoordAtOne_ne_zero hX0); nlinarith
  have hLL : k.interpolatedNorm p.2 = ‖localCoordAtOne p.2‖ := interpolatedNorm_eq_norm_localCoordAtOne hc hw1.le
  have hp1 : ‖p.1‖ ^ 2 < tubeRadius k ^ 2 * ‖localCoordAtOne p.2‖ := by
    have h := hp.2.1; rw [hLL] at h
    have hs := Real.sq_sqrt (norm_nonneg (localCoordAtOne p.2))
    have := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
    rw [mul_pow, hs] at this; exact this
  have hXp : 0 < ‖localCoordAtOne p.2‖ := norm_pos_iff.2 hX0
  set X' := p.1 ^ 2 / localCoordAtOne p.2 with hX'def
  have hX'n : ‖X'‖ < tubeRadius k ^ 2 := by
    rw [hX'def, norm_div, norm_pow, div_lt_iff₀ hXp]; nlinarith
  have hX'0 : X' ≠ 0 := div_ne_zero (pow_ne_zero 2 hp.1) hX0
  have hX'2 : X' ≠ 2 := by
    intro h; rw [h] at hX'n; norm_num at hX'n; nlinarith
  set f := (2 + X') / (2 - X') with hfdef
  have hXf : localCoordAtOne f = X' := localCoordAtOne_two_add_div_two_sub hX'2
  have hXf0 : localCoordAtOne f ≠ 0 := by rw [hXf]; exact hX'0
  have hf1 : ‖f - 1‖ < k.cutoffRadius := by
    have := norm_sub_one_le_two_mul_norm_localCoordAtOne (w := f) (by rw [hXf]; nlinarith) (add_one_ne_zero_of_localCoordAtOne_ne_zero hXf0)
    rw [hXf] at this; nlinarith
  have hLLf : k.interpolatedNorm f = ‖p.1‖ ^ 2 / ‖localCoordAtOne p.2‖ := by
    rw [interpolatedNorm_eq_norm_localCoordAtOne hc hf1.le, hXf, hX'def, norm_div, norm_pow]
  have hn : 0 < ‖p.1‖ := norm_pos_iff.2 hp.1
  have hsq : Real.sqrt ‖localCoordAtOne p.2‖ < tubeRadius k := by
    rw [Real.sqrt_lt' hd0]; exact hXn2
  have hsp : 0 < Real.sqrt ‖localCoordAtOne p.2‖ := Real.sqrt_pos.2 hXp
  refine ⟨(p.1, f), ⟨hp.1, ?_, ?_, ?_⟩, ⟨hw1, hf1, rfl, ?_⟩⟩
  · simp only
    rw [hLLf, Real.sqrt_div' _ (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    rw [mul_div_assoc', lt_div_iff₀ hsp]; nlinarith
  · intro h; simp only at h; rw [h] at hf1; norm_num at hf1; linarith
  · intro h; simp only at h; apply hXf0; rw [h]; unfold localCoordAtOne; simp
  · simp only; rw [hXf, hX'def]; field_simp
end

end MonopoleEquations.TubeDepthComparison
