import MonopoleEquations.QuotientGluingModel.ScaledLogNormContinuity
open scoped Manifold ContDiff Topology
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing Complex

noncomputable section
namespace MonopoleEquations.TubeChartOpenDomains
variable {g : GluingData}

lemma neckProfileAtZero_le_smoothRamp_div_four (P : g.CutoffProfileProperties) (f : ℂ) : neckProfileAtZero f ≤ smoothRampFromFour (-logNorm (localCoordAtOne f)) / 4 := by
  unfold neckProfileAtZero; linarith [(P.smoothRamp_nonneg_and_le_max (-logNorm (transitionAtZero f))).1]
lemma neckProfileAtInfinity_le_smoothRamp_div_four (P : g.CutoffProfileProperties) (f : ℂ) : neckProfileAtInfinity f ≤ smoothRampFromFour (-logNorm (localCoordAtOne f)) / 4 := by
  unfold neckProfileAtInfinity; linarith [(P.smoothRamp_nonneg_and_le_max (-logNorm (transitionAtInfinity f))).1]

lemma sqrt_interpolatedNorm_div_two_le_exp_neg (P : g.CutoffProfileProperties) (B : BasicCutoffProperties) (hc0 : 0 < g.params.cutoffRadius) (hc4 : g.params.cutoffRadius < 1 / 1000) {f : ℂ}
    (hf : f ≠ 1) {r : ℝ} (hr : r ≤ smoothRampFromFour (-logNorm (localCoordAtOne f)) / 4) :
    Real.sqrt (g.params.interpolatedNorm f) / 2 ≤ Real.exp (-r) := by
  have hL := B.interpolatedNorm_le g.params f hc0 (by linarith)
  have hp := P.smoothRamp_nonneg_and_le_max (-logNorm (localCoordAtOne f))
  set x := logNorm (localCoordAtOne f) with hx
  have hr' : r ≤ max (-x) 0 / 4 := by linarith [hp.2]
  by_cases h0 : 0 ≤ x
  · have hm : max (-x) 0 = 0 := max_eq_right (by linarith)
    rw [hm] at hr'
    have h1 : (1 : ℝ) ≤ Real.exp (-r) := Real.one_le_exp (by linarith)
    have h2 : Real.sqrt (g.params.interpolatedNorm f) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)] <;> nlinarith
    linarith
  · push Not at h0
    have hm : max (-x) 0 = -x := max_eq_left (by linarith)
    rw [hm] at hr'
    set a := ‖localCoordAtOne f‖ with ha
    have ha0 : a ≠ 0 := by
      intro h; rw [hx, logNorm, ← ha, h, Real.log_zero] at h0; exact lt_irrefl _ h0
    have hapos : 0 < a := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha0)
    have hxa : x = Real.log a := rfl
    have ha1 : a < 1 := by
      by_contra h; push Not at h; have := Real.log_nonneg h; linarith
    have hf1 : f + 1 ≠ 0 := by
      intro h; apply ha0; rw [ha]; unfold localCoordAtOne; rw [h, div_zero, norm_zero]
    have hnorm : a * ‖f + 1‖ = 2 * ‖f - 1‖ := by
      rw [ha]; unfold localCoordAtOne; rw [norm_div, norm_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hf1)]
      norm_num
    have htri : ‖f + 1‖ ≤ ‖f - 1‖ + 2 := by
      have : f + 1 = (f - 1) + 2 := by ring
      rw [this]; exact (norm_add_le _ _).trans (by norm_num)
    have hp1 : 0 < ‖f + 1‖ := norm_pos_iff.2 hf1
    have h4 : ‖f + 1‖ < 4 := by nlinarith
    have hLL : g.params.interpolatedNorm f ≤ 4 * a := by nlinarith [hL.2]
    have hea : a = Real.exp x := by rw [hxa, Real.exp_log hapos]
    have he2 : Real.exp x ≤ Real.exp (x / 2) := Real.exp_le_exp.2 (by linarith)
    have hsq : (2 * Real.exp (x / 4)) ^ 2 = 4 * Real.exp (x / 2) := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2 <;> push_cast <;> ring
    have h2 : Real.sqrt (g.params.interpolatedNorm f) ≤ 2 * Real.exp (x / 4) := by
      rw [Real.sqrt_le_left (by positivity)]; rw [hsq]; linarith
    have h3 : Real.exp (x / 4) ≤ Real.exp (-r) := Real.exp_le_exp.2 (by linarith)
    linarith

end MonopoleEquations.TubeChartOpenDomains

namespace MonopoleEquations.TubeChartOpenDomains
variable {g : GluingData}

lemma norm_mul_exp_neg_depth_le_div_sqrt_interpolatedNorm (P : g.CutoffProfileProperties) (B : BasicCutoffProperties) (hc0 : 0 < g.params.cutoffRadius) (hc4 : g.params.cutoffRadius < 1 / 1000) {N f : ℂ}
    (hf : f ≠ 1) {r : ℝ} (hr : r ≤ smoothRampFromFour (-logNorm (localCoordAtOne f)) / 4) :
    ‖N‖ * (Real.exp (-g.depth / 2) / 2) ≤ ‖N * ((Real.exp (-g.depth / 2 - r) : ℝ) : ℂ)‖ / Real.sqrt (g.params.interpolatedNorm f) := by
  have hL := B.interpolatedNorm_pos g.params f hc0 (by linarith) hf
  have hs : 0 < Real.sqrt (g.params.interpolatedNorm f) := Real.sqrt_pos.2 hL
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, le_div_iff₀ hs]
  have key := sqrt_interpolatedNorm_div_two_le_exp_neg P B hc0 hc4 hf hr
  have he : Real.exp (-g.depth / 2 - r) = Real.exp (-g.depth / 2) * Real.exp (-r) := by
    rw [← Real.exp_add]; ring_nf
  rw [he]
  have h0 : 0 ≤ ‖N‖ * Real.exp (-g.depth / 2) := by positivity
  calc ‖N‖ * (Real.exp (-g.depth / 2) / 2) * Real.sqrt (g.params.interpolatedNorm f)
      = ‖N‖ * Real.exp (-g.depth / 2) * (Real.sqrt (g.params.interpolatedNorm f) / 2) := by ring
    _ ≤ ‖N‖ * Real.exp (-g.depth / 2) * Real.exp (-r) := mul_le_mul_of_nonneg_left key h0
    _ = ‖N‖ * (Real.exp (-g.depth / 2) * Real.exp (-r)) := by ring

lemma expNegDepth_pos : 0 < g.expNegDepth := Real.exp_pos _

lemma norm_mul_expNegDepth_le_mul_max_one_norm {N w : ℂ} : ‖N‖ * g.expNegDepth ≤ ‖N * (g.expNegDepth : ℂ)‖ * max 1 ‖w‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg expNegDepth_pos.le]
  exact le_mul_of_one_le_right (mul_nonneg (norm_nonneg _) expNegDepth_pos.le) (le_max_left _ _)

lemma norm_mul_expNegDepth_pow_three_le_div_cutoffOneSub (P : g.CutoffProfileProperties) {N w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    ‖N‖ * g.expNegDepth ^ 3 / 4 ≤ ‖N * (g.expNegDepth : ℂ) ^ 3 / cutoffOneSubAtThreePoints w‖ * max 1 ‖w‖ := by
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg expNegDepth_pos.le]
  have hpos : 0 < ‖cutoffOneSubAtThreePoints w‖ := norm_pos_iff.2 (P.cutoffOneSub_ne_zero w hw0 hw1)
  have hle : ‖cutoffOneSubAtThreePoints w‖ ≤ 4 * max 1 ‖w‖ := by
    have h1 := (P.norm_cutoffOneSub_comparable w hw0).2
    have h2 : ‖1 - w‖ ≤ 1 + ‖w‖ := (norm_sub_le _ _).trans (by simp)
    have h3 := le_max_left 1 ‖w‖
    have h4 := le_max_right 1 ‖w‖
    linarith
  have hM : 0 < max 1 ‖w‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hn : 0 ≤ ‖N‖ * g.expNegDepth ^ 3 := mul_nonneg (norm_nonneg _) (pow_nonneg expNegDepth_pos.le 3)
  calc ‖N‖ * g.expNegDepth ^ 3 / 4 = ‖N‖ * g.expNegDepth ^ 3 / (4 * max 1 ‖w‖) * max 1 ‖w‖ := by field_simp
    _ ≤ ‖N‖ * g.expNegDepth ^ 3 / ‖cutoffOneSubAtThreePoints w‖ * max 1 ‖w‖ := by gcongr

lemma norm_exp_neg_ofReal_mul_I (x : ℝ) : ‖exp (-(x : ℂ) * I)‖ = 1 := by
  rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

lemma norm_mul_expNegDepth_mul_norm_sub_one_le (P : g.CutoffProfileProperties) {N w : ℂ} (hw0 : w ≠ 0) (a b : ℝ) :
    ‖N‖ * g.expNegDepth * (‖w - 1‖ / 2) ≤
      ‖N * (g.expNegDepth : ℂ) * cutoffOneSubAtThreePoints w⁻¹ * exp (-(a : ℂ) * I)‖ * max 1 ‖w * exp (-(b : ℂ) * I)‖ := by
  rw [norm_mul, norm_mul, norm_mul, norm_exp_neg_ofReal_mul_I, norm_mul, norm_exp_neg_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg expNegDepth_pos.le, mul_one, mul_one]
  have hs := (P.norm_cutoffOneSub_comparable w⁻¹ (inv_ne_zero hw0)).1
  have hid : ‖1 - w⁻¹‖ * ‖w‖ = ‖w - 1‖ := by
    rw [← norm_mul]; congr 1; field_simp
  have hn : 0 ≤ ‖N‖ * g.expNegDepth := mul_nonneg (norm_nonneg _) expNegDepth_pos.le
  calc ‖N‖ * g.expNegDepth * (‖w - 1‖ / 2) = ‖N‖ * g.expNegDepth * (‖1 - w⁻¹‖ / 2 * ‖w‖) := by rw [← hid]; ring
    _ ≤ ‖N‖ * g.expNegDepth * (‖cutoffOneSubAtThreePoints w⁻¹‖ * max 1 ‖w‖) := by
        apply mul_le_mul_of_nonneg_left _ hn
        exact mul_le_mul hs (le_max_right _ _) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

lemma exp_neg_mul_heightUnit_div_two_le_norm_sub_one (hr0 : 0 < g.heightUnit) {w : ℂ} (hw1 : w ≠ 1) (h : -1050 ≤ g.scaledLogNorm (localCoordAtOne w)) :
    Real.exp (-1050 * g.heightUnit) / 2 ≤ ‖w - 1‖ := by
  have hη : Real.exp (-1050 * g.heightUnit) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  by_cases hx : localCoordAtOne w = 0
  · have hw : w + 1 = 0 := by
      unfold localCoordAtOne at hx
      rcases div_eq_zero_iff.1 hx with h1 | h1
      · exact absurd (by linear_combination h1 / 2) (sub_ne_zero.2 hw1)
      · exact h1
    have : w - 1 = -2 := by linear_combination hw
    have h2 : ‖w - 1‖ = 2 := by rw [this]; norm_num
    linarith
  · have ha : 0 < ‖localCoordAtOne w‖ := norm_pos_iff.2 hx
    have hlog : -1050 * g.heightUnit ≤ Real.log ‖localCoordAtOne w‖ := by
      unfold GluingData.scaledLogNorm logNorm at h; rw [le_div_iff₀ hr0] at h; linarith
    have hη' : Real.exp (-1050 * g.heightUnit) ≤ ‖localCoordAtOne w‖ := by
      rw [← Real.exp_log ha]; exact Real.exp_le_exp.2 hlog
    by_cases h1 : 1 ≤ ‖w - 1‖
    · linarith
    · push Not at h1
      have hw1' : w + 1 ≠ 0 := by
        intro h0; have : w - 1 = -2 := by linear_combination h0
        rw [this] at h1; norm_num at h1
      have htri : 2 ≤ ‖w + 1‖ + ‖w - 1‖ := by
        have : (2 : ℂ) = (w + 1) - (w - 1) := by ring
        calc (2 : ℝ) = ‖(2 : ℂ)‖ := by norm_num
          _ = ‖(w + 1) - (w - 1)‖ := by rw [← this]
          _ ≤ _ := norm_sub_le _ _
      have htri2 : ‖w + 1‖ ≤ ‖w - 1‖ + 2 := by
        have : w + 1 = (w - 1) + 2 := by ring
        rw [this]; exact (norm_add_le _ _).trans (by norm_num)
      have hX : ‖localCoordAtOne w‖ * ‖w + 1‖ = 2 * ‖w - 1‖ := by
        unfold localCoordAtOne; rw [norm_div, norm_mul, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw1')]; norm_num
      nlinarith

end MonopoleEquations.TubeChartOpenDomains
