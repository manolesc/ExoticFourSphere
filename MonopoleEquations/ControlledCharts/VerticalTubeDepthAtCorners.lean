import MonopoleEquations.ControlledCharts.LocalCoordinateNearOne
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.TubeDepthComparison

section
variable {k : Parameters} {s1 : ℝ} (N : ConstantBounds k s1)
include N

lemma tubeRadius_lt_and_lt_cutoffRadius : tubeRadius k < 1 / 1000 ∧ tubeRadius k < k.cutoffRadius := by
  have := N.cutoffRadius_pos; have := N.cutoffRadius_lt; have := N.tubeRadius_lt
  have h4 : k.cutoffRadius ^ 4 ≤ k.cutoffRadius := by
    have : k.cutoffRadius ^ 4 = k.cutoffRadius * k.cutoffRadius ^ 3 := by ring
    rw [this]; exact mul_le_of_le_one_right N.cutoffRadius_pos.le (pow_le_one₀ N.cutoffRadius_pos.le (by linarith))
  constructor <;> nlinarith
lemma eight_le_of_constantBounds : 8 ≤ s1 := by linarith [N.two_mul_depthThreshold_add_two_le, N.three_le_depthThreshold]
lemma exp_neg_half_lt_tubeRadius_mul_and_sq : Real.exp (-(s1 / 2)) < tubeRadius k * k.cutoffRadius / 2 ∧ Real.exp (-(s1 / 2)) < tubeRadius k ^ 2 := by
  have := N.exp_neg_half_le; have := N.tubeRadius_pos; have := N.cutoffRadius_pos; have := N.cutoffRadius_lt; have := (tubeRadius_lt_and_lt_cutoffRadius N).1
  constructor <;> nlinarith [mul_pos N.tubeRadius_pos N.cutoffRadius_pos, mul_pos (mul_pos N.tubeRadius_pos N.tubeRadius_pos) N.cutoffRadius_pos]
lemma exp_neg_le_exp_neg_half : Real.exp (-s1) ≤ Real.exp (-(s1 / 2)) :=
  Real.exp_le_exp.2 (by linarith [eight_le_of_constantBounds N])
end

lemma cutoffRadius_le_sqrt {k : Parameters} {x : ℝ} (hc : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1) (h : k.cutoffRadius ≤ x) : k.cutoffRadius ≤ Real.sqrt x := by
  calc k.cutoffRadius = Real.sqrt (k.cutoffRadius ^ 2) := (Real.sqrt_sq hc.le).symm
    _ ≤ Real.sqrt x := Real.sqrt_le_sqrt (by nlinarith)

lemma logNorm_neg (z : ℂ) : logNorm (-z) = logNorm z := by unfold logNorm; rw [norm_neg]
lemma logNorm_inv (z : ℂ) : logNorm z⁻¹ = -logNorm z := by unfold logNorm; rw [norm_inv, Real.log_inv]
lemma logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  unfold logNorm; rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)]
lemma logNorm_le_norm (z : ℂ) : logNorm z ≤ ‖z‖ := Real.log_le_self (norm_nonneg z)
lemma neg_logNorm_le_neg_log_of_le_norm {z : ℂ} {r : ℝ} (hr : 0 < r) (h : r ≤ ‖z‖) : -logNorm z ≤ -Real.log r := by
  unfold logNorm; linarith [Real.log_le_log hr h]

lemma localCoordAtOne_ne_zero {w : ℂ} (h1 : w ≠ 1) (h2 : w + 1 ≠ 0) : localCoordAtOne w ≠ 0 := by
  unfold localCoordAtOne; exact div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.2 h1)) h2
lemma add_one_ne_zero_of_localCoordAtOne_ne_zero {w : ℂ} (h : localCoordAtOne w ≠ 0) : w + 1 ≠ 0 := by
  intro h'; apply h; unfold localCoordAtOne; rw [h', div_zero]

lemma smoothRamp_eq_zero_of_le_log_two {a s : ℝ} (ha : 3 ≤ a) (h : s ≤ Real.log 2) : smoothRamp a s = 0 :=
  smoothRamp_of_le (by linarith [Real.log_two_lt_d9])

section
variable {k : Parameters} {s1 : ℝ} (N : ConstantBounds k s1) {p : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k)
include N hp

lemma norm_fst_le_tubeRadius : ‖p.1‖ ≤ tubeRadius k :=
  le_trans (le_mul_of_one_le_right (norm_nonneg _) (le_max_left _ _)) hp.2.1.le
lemma norm_fst_mul_snd_le_tubeRadius : ‖p.1 * p.2‖ ≤ tubeRadius k := by
  rw [norm_mul]
  exact le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _)) hp.2.1.le

lemma verticalTubeDepth_eq_of_isCornerZeroInfinity {p' : ComplexTwoSpace} (hR : IsCornerZeroInfinity p p') {a : ℝ} (ha : 3 ≤ a) : verticalTubeDepth a p' = -2 * logNorm p.2 := by
  obtain ⟨h1, h2⟩ := hR
  have hp1 := norm_fst_le_tubeRadius N hp
  have hd := (tubeRadius_lt_and_lt_cutoffRadius N).1
  have hf : 3 ≤ ‖p'.2‖ := by
    have hne : 2 * p'.2 - 1 ≠ 0 := by
      intro h; apply hp.1; rw [h1]; unfold transitionAtInfinity; rw [h, div_zero]
    have e : ‖p.1‖ * ‖2 * p'.2 - 1‖ = 2 := by
      rw [h1]; unfold transitionAtInfinity; rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hne)]; norm_num
    have t : ‖2 * p'.2 - 1‖ ≤ 2 * ‖p'.2‖ + 1 := by
      have := norm_sub_le (2 * p'.2) 1; rw [norm_mul] at this; norm_num at this; linarith
    nlinarith [norm_nonneg p.1, norm_nonneg (2 * p'.2 - 1)]
  have hX := neg_logNorm_le_neg_log_of_le_norm one_pos (one_le_norm_localCoordAtOne_of_three_le_norm hf)
  rw [Real.log_one, neg_zero] at hX
  unfold verticalTubeDepth; rw [← h2, smoothRamp_of_le (by linarith)]; ring

lemma exists_mem_verticalTubeDomain_isCornerZeroInfinity (hb : s1 < -2 * logNorm p.2) : ∃ p' ∈ verticalTubeDomain k, IsCornerZeroInfinity p p' := by
  have hp1 := norm_fst_le_tubeRadius N hp
  have hd := (tubeRadius_lt_and_lt_cutoffRadius N).1
  have hpi : 1000 ≤ ‖p.1⁻¹‖ := by
    rw [norm_inv]; rw [le_inv_comm₀ (by norm_num) (norm_pos_iff.2 hp.1)]; linarith
  have hf : 3 ≤ ‖p.1⁻¹ + 1 / 2‖ := by
    have := norm_sub_norm_le p.1⁻¹ (-(1 / 2 : ℂ)); simp at this; norm_num at this ⊢; rw [norm_inv] at hpi; linarith
  have hc := N.cutoffRadius_pos; have hc1 := N.cutoffRadius_lt
  have hLL : k.cutoffRadius ≤ k.interpolatedNorm (p.1⁻¹ + 1 / 2) := by
    have := min_le_interpolatedNorm hc (p.1⁻¹ + 1 / 2)
    rwa [min_eq_right (by linarith [one_le_norm_localCoordAtOne_of_three_le_norm hf])] at this
  have hs := cutoffRadius_le_sqrt hc (by linarith) hLL
  have h2 : ‖p.2‖ < Real.exp (-(s1 / 2)) := norm_lt_exp_neg_of_lt_neg_logNorm (by linarith)
  have he := (exp_neg_half_lt_tubeRadius_mul_and_sq N).1
  refine ⟨(p.2, p.1⁻¹ + 1 / 2), ⟨hp.2.2.1, ?_, ?_, ?_⟩, ?_, rfl⟩
  · calc ‖p.2‖ < tubeRadius k * k.cutoffRadius / 2 := by linarith
      _ ≤ tubeRadius k * Real.sqrt (k.interpolatedNorm (p.1⁻¹ + 1 / 2)) := by nlinarith [N.tubeRadius_pos]
  · intro h; simp only at h; rw [h] at hf; norm_num at hf
  · intro h; simp only at h; rw [h] at hf; norm_num at hf
  · have h0 := hp.1
    show p.1 = transitionAtInfinity (p.1⁻¹ + 1 / 2)
    unfold transitionAtInfinity
    have : 2 * (p.1⁻¹ + 1 / 2) - 1 = 2 * p.1⁻¹ := by ring
    rw [this]; field_simp
end

lemma norm_le_two_mul_norm_of_mul_two_add_eq {z f : ℂ} (hz : ‖z‖ ≤ 1 / 2) (e : f * (2 + z) = 2 * z) : ‖f‖ ≤ 2 * ‖z‖ ∧ 2 + z ≠ 0 := by
  have t : 1 ≤ ‖2 + z‖ := by
    have := norm_sub_le (2 + z) z; simp at this; linarith
  have e' := congrArg norm e; rw [norm_mul, norm_mul] at e'; norm_num at e'
  refine ⟨by nlinarith [norm_nonneg f], ?_⟩
  intro h; rw [h] at t; simp at t; norm_num at t

section
variable {k : Parameters} {s1 : ℝ} (N : ConstantBounds k s1) {p : ComplexTwoSpace} (hp : p ∈ horizontalTubeDomain k)
include N hp

lemma verticalTubeDepth_eq_of_isCornerInfinityZero {p' : ComplexTwoSpace} (hR : IsCornerInfinityZero p p') {a : ℝ} (ha : 3 ≤ a) : verticalTubeDepth a p' = 2 * logNorm p.2 := by
  obtain ⟨h1, h2⟩ := hR
  have hz := norm_fst_mul_snd_le_tubeRadius N hp
  have hd := (tubeRadius_lt_and_lt_cutoffRadius N).1
  have hz0 : -(p.1 * p.2) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hp.1 hp.2.2.1)
  have hne : 2 - p'.2 ≠ 0 := by
    intro h; apply hz0; rw [← h2]; unfold transitionAtZero; rw [h, div_zero]
  have e : p'.2 * (2 + -(p.1 * p.2)) = 2 * -(p.1 * p.2) := by
    rw [← h2]; unfold transitionAtZero; field_simp; ring
  have hzn : ‖-(p.1 * p.2)‖ ≤ 1 / 2 := by rw [norm_neg]; linarith
  have hf := (norm_le_two_mul_norm_of_mul_two_add_eq hzn e).1
  rw [norm_neg] at hf
  have hX := neg_logNorm_le_neg_log_of_le_norm (by norm_num) (half_le_norm_localCoordAtOne_of_norm_le_half (f := p'.2) (by linarith))
  rw [one_div, Real.log_inv, neg_neg] at hX
  unfold verticalTubeDepth; rw [h1, logNorm_neg, logNorm_inv, smoothRamp_eq_zero_of_le_log_two ha hX]; ring

lemma exists_mem_verticalTubeDomain_isCornerInfinityZero (hb : s1 < 2 * logNorm p.2) : ∃ p' ∈ verticalTubeDomain k, IsCornerInfinityZero p p' := by
  have hz := norm_fst_mul_snd_le_tubeRadius N hp
  have hd := (tubeRadius_lt_and_lt_cutoffRadius N).1
  have hz0 : -(p.1 * p.2) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hp.1 hp.2.2.1)
  set z := -(p.1 * p.2) with hzdef
  have hzd : ‖z‖ ≤ tubeRadius k := by rw [hzdef, norm_neg]; exact hz
  have hzn : ‖z‖ ≤ 1 / 2 := by linarith
  set f := 2 * z / (2 + z) with hfdef
  have h2z : 2 + z ≠ 0 := by
    intro h; have : z = -2 := by linear_combination h
    rw [this] at hzn; norm_num at hzn
  have e : f * (2 + z) = 2 * z := by rw [hfdef]; field_simp
  have hf := (norm_le_two_mul_norm_of_mul_two_add_eq hzn e).1
  have hc := N.cutoffRadius_pos; have hc1 := N.cutoffRadius_lt
  have hLL : k.cutoffRadius ≤ k.interpolatedNorm f := by
    have := min_le_interpolatedNorm hc f
    rwa [min_eq_right (by linarith [half_le_norm_localCoordAtOne_of_norm_le_half (f := f) (by linarith)])] at this
  have hs := cutoffRadius_le_sqrt hc (by linarith) hLL
  have h2 : Real.exp (s1 / 2) < ‖p.2‖ := exp_lt_norm_of_lt_logNorm (by linarith [eight_le_of_constantBounds N]) (by linarith)
  have he := (exp_neg_half_lt_tubeRadius_mul_and_sq N).1
  have hi : ‖p.2‖⁻¹ < Real.exp (-(s1 / 2)) := by
    rw [Real.exp_neg]; exact inv_strictAnti₀ (Real.exp_pos _) h2
  refine ⟨(-p.2⁻¹, f), ⟨neg_ne_zero.2 (inv_ne_zero hp.2.2.1), ?_, ?_, ?_⟩, rfl, ?_⟩
  · simp only [norm_neg, norm_inv]
    calc ‖p.2‖⁻¹ < tubeRadius k * k.cutoffRadius / 2 := by linarith
      _ ≤ tubeRadius k * Real.sqrt (k.interpolatedNorm f) := by nlinarith [N.tubeRadius_pos]
  · exact div_ne_zero (mul_ne_zero two_ne_zero hz0) h2z
  · intro h; simp only at h; rw [h] at hf; norm_num at hf; linarith
  · show transitionAtZero f = z
    unfold transitionAtZero; rw [hfdef]
    have h4 : (2 : ℂ) - 2 * z / (2 + z) = 4 / (2 + z) := by field_simp; ring
    rw [h4]; field_simp; norm_num

lemma horizontalTubeDepth_eq_of_isNodeCorner {p' : ComplexTwoSpace} (hR : IsNodeCorner k p p') {a : ℝ} (ha : 3 ≤ a) : horizontalTubeDepth a p' = -logNorm (localCoordAtOne p.2) := by
  obtain ⟨-, h2, -, h4⟩ := hR
  have hc1 := N.cutoffRadius_lt
  have t : ‖p'.2‖ ≤ ‖p'.2 - 1‖ + 1 := by
    have := norm_add_le (p'.2 - 1) 1; simp at this; linarith
  have := logNorm_le_norm p'.2
  unfold horizontalTubeDepth; rw [h4, logNorm_neg, smoothRamp_of_le (by linarith)]; ring

lemma exists_mem_horizontalTubeDomain_isNodeCorner (hb : s1 < -logNorm (localCoordAtOne p.2)) : ∃ p' ∈ horizontalTubeDomain k, IsNodeCorner k p p' := by
  have hp1 := norm_fst_le_tubeRadius N hp
  have hd := tubeRadius_lt_and_lt_cutoffRadius N
  have hc := N.cutoffRadius_pos; have hc1 := N.cutoffRadius_lt
  have hs8 := eight_le_of_constantBounds N
  have hX0 : localCoordAtOne p.2 ≠ 0 := ne_zero_of_lt_neg_logNorm (by linarith) hb
  have hXn : ‖localCoordAtOne p.2‖ < tubeRadius k * k.cutoffRadius / 2 :=
    lt_of_lt_of_le (norm_lt_exp_neg_of_lt_neg_logNorm hb) (le_trans (exp_neg_le_exp_neg_half N) (exp_neg_half_lt_tubeRadius_mul_and_sq N).1.le)
  have hdc : tubeRadius k * k.cutoffRadius / 2 ≤ 1 / 2000 := by nlinarith [N.tubeRadius_pos]
  have hw1 : ‖p.2 - 1‖ < k.cutoffRadius := by
    have := norm_sub_one_le_two_mul_norm_localCoordAtOne (by linarith) (add_one_ne_zero_of_localCoordAtOne_ne_zero hX0); nlinarith [N.tubeRadius_pos]
  set f := (2 + -p.1) / (2 - -p.1) with hfdef
  have hp2 : -p.1 ≠ 2 := by
    intro h; have := congrArg norm h; rw [norm_neg] at this; norm_num at this; linarith
  have hXf : localCoordAtOne f = -p.1 := localCoordAtOne_two_add_div_two_sub hp2
  have hXf0 : localCoordAtOne f ≠ 0 := by rw [hXf]; exact neg_ne_zero.2 hp.1
  have hf1 : ‖f - 1‖ ≤ 2 * ‖p.1‖ := by
    have := norm_sub_one_le_two_mul_norm_localCoordAtOne (w := f) (by rw [hXf, norm_neg]; linarith) (add_one_ne_zero_of_localCoordAtOne_ne_zero hXf0)
    rwa [hXf, norm_neg] at this
  have hfn : ‖f‖ ≤ 2 := by
    have := norm_add_le (f - 1) 1; simp at this; linarith
  have h2d : 2 * tubeRadius k < k.cutoffRadius := by
    have h4 : k.cutoffRadius ^ 4 ≤ k.cutoffRadius := by
      have : k.cutoffRadius ^ 4 = k.cutoffRadius * k.cutoffRadius ^ 3 := by ring
      rw [this]; exact mul_le_of_le_one_right hc.le (pow_le_one₀ hc.le (by linarith))
    linarith [N.tubeRadius_lt]
  refine ⟨(-localCoordAtOne p.2, f), ⟨neg_ne_zero.2 hX0, ?_, ?_, ?_⟩, ⟨hw1, by simp only; linarith, ?_, rfl⟩⟩
  · simp only [norm_neg]
    calc ‖localCoordAtOne p.2‖ * max 1 ‖f‖ ≤ ‖localCoordAtOne p.2‖ * 2 :=
          mul_le_mul_of_nonneg_left (max_le (by norm_num) hfn) (norm_nonneg _)
      _ < tubeRadius k := by nlinarith [N.tubeRadius_pos]
  · intro h; simp only at h; rw [h] at hf1; norm_num at hf1; linarith
  · intro h; simp only at h; apply hXf0; rw [h]; unfold localCoordAtOne; simp
  · simp only; rw [hXf, neg_neg]
end

end MonopoleEquations.TubeDepthComparison
