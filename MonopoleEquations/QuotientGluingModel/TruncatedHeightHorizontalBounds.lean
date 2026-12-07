import MonopoleEquations.QuotientGluingModel.TruncatedHeightConstants
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TruncatedHeightFunction
open MonopoleEquations.BubbleGluing

lemma expNegDepth_pos (g : GluingData) : 0 < g.expNegDepth := Real.exp_pos _

lemma log_max_one (x : ℝ) (hx : 0 < x) : Real.log (max 1 x) = max 0 (Real.log x) := by
  rcases le_total x 1 with h | h
  · rw [max_eq_left h, Real.log_one, max_eq_left (Real.log_nonpos hx.le h)]
  · rw [max_eq_right h, max_eq_right (Real.log_nonneg h)]

lemma truncatedHeight_vertical (g : GluingData) (D : TubeFace) (hD : D = .vertical ∨ D = .verticalDeck ∨ D = .verticalInv) (p : ComplexTwoSpace) :
    g.truncatedHeight D p = g.scaledLogNorm p.1 + 1 / 4 * max 0 (-500 - (g.scaledLogNorm (transitionAtZero p.2) + 2000 / 3)) +
      1 / 4 * max 0 (-500 - (g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3)) := by
  rcases hD with rfl | rfl | rfl <;> simp [GluingData.truncatedHeight, Fin.sum_univ_three, endSlope, GluingData.neighborOffset] <;> ring

lemma truncatedHeight_verticalInvDeck (g : GluingData) (p : ComplexTwoSpace) :
    g.truncatedHeight .verticalInvDeck p = g.scaledLogNorm p.1 + 1 / 4 * max 0 (-500 - (g.scaledLogNorm (transitionAtInfinity p.2) + 2000 / 3)) +
      1 / 4 * max 0 (-500 - (g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3)) := by
  simp [GluingData.truncatedHeight, Fin.sum_univ_three, endSlope, GluingData.neighborOffset]; ring

lemma truncatedHeight_horizontal (g : GluingData) (D : TubeFace) (hD : D = .horizontal ∨ D = .horizontalNegDeck) (p : ComplexTwoSpace) :
    g.truncatedHeight D p = g.scaledLogNorm p.1 + max 0 (-500 - (1000 / 3 - g.scaledLogNorm p.2)) := by
  rcases hD with rfl | rfl <;> simp [GluingData.truncatedHeight, Fin.sum_univ_three, endSlope, GluingData.neighborOffset]

lemma truncatedHeight_horizontalDeck (g : GluingData) (p : ComplexTwoSpace) :
    g.truncatedHeight .horizontalDeck p = g.scaledLogNorm p.1 + max 0 (-500 - (g.scaledLogNorm (localCoordAtOne p.2) + 1000)) := by
  simp [GluingData.truncatedHeight, Fin.sum_univ_three, endSlope, GluingData.neighborOffset]

lemma truncatedHeight_horizontalNeg (g : GluingData) (p : ComplexTwoSpace) :
    g.truncatedHeight .horizontalNeg p = g.scaledLogNorm p.1 + max 0 (-500 - (g.scaledLogNorm p.2 + 1000 / 3)) + max 0 (-500 - (1000 / 3 - g.scaledLogNorm p.2)) := by
  simp [GluingData.truncatedHeight, Fin.sum_univ_three, endSlope, GluingData.neighborOffset]; ring

lemma norm_exp_neg_ofReal_mul_I (r : ℝ) : ‖Complex.exp (-(r : ℂ) * I)‖ = 1 := by
  rw [← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _

lemma relativeNormalSize_fromNormalized_of_horizontal (g : GluingData) (D : TubeFace) (hD : D = .horizontal ∨ D = .horizontalNegDeck) (p : ComplexTwoSpace) :
    relativeNormalSize g.params D (g.fromNormalized D p) = ‖p.1‖ * g.expNegDepth * max 1 ‖p.2‖ := by
  rcases hD with rfl | rfl <;>
    simp [relativeNormalSize, GluingData.fromNormalized, Complex.norm_real, abs_of_pos (expNegDepth_pos g)]

lemma relativeNormalSize_fromNormalized_horizontalDeck (g : GluingData) (p : ComplexTwoSpace) :
    relativeNormalSize g.params .horizontalDeck (g.fromNormalized .horizontalDeck p) = ‖p.1‖ * g.expNegDepth ^ 3 / ‖cutoffOneSubAtThreePoints p.2‖ * max 1 ‖p.2‖ := by
  simp [relativeNormalSize, GluingData.fromNormalized, Complex.norm_real, abs_of_pos (expNegDepth_pos g)]

lemma relativeNormalSize_fromNormalized_horizontalNeg (g : GluingData) (p : ComplexTwoSpace) :
    relativeNormalSize g.params .horizontalNeg (g.fromNormalized .horizontalNeg p) = ‖p.1‖ * g.expNegDepth * ‖cutoffOneSubAtThreePoints p.2⁻¹‖ * max 1 ‖p.2‖ := by
  simp only [relativeNormalSize, GluingData.fromNormalized, norm_mul, norm_exp_neg_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (expNegDepth_pos g), mul_one]

lemma horizontal_relativeSize_le_exp_of_height_le (g : GluingData) (hP : g.CutoffProfileProperties) (p : ComplexTwoSpace) (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0)
    (hht : g.scaledLogNorm p.1 + max 0 (-500 - (1000 / 3 - g.scaledLogNorm p.2)) ≤ 2) :
    ‖p.1‖ * g.expNegDepth * max 1 ‖p.2‖ ≤ Real.exp (-g.depth / 100) := by
  have ha : 0 < ‖p.1‖ := norm_pos_iff.2 h1
  have hw : 0 < ‖p.2‖ := norm_pos_iff.2 h2
  have hM : 0 < max 1 ‖p.2‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hq := expNegDepth_pos g
  have hpos : 0 < ‖p.1‖ * g.expNegDepth * max 1 ‖p.2‖ := by positivity
  rw [← Real.log_le_iff_le_exp hpos, Real.log_mul (by positivity) hM.ne', Real.log_mul ha.ne' hq.ne',
    GluingData.expNegDepth, Real.log_exp, log_max_one _ hw]
  have hr := heightUnit_pos g hP
  have e1 := heightUnit_mul_scaledLogNorm g hP p.1
  have e2 := heightUnit_mul_scaledLogNorm g hP p.2
  have eL := depth_eq g
  have hh := mul_le_mul_of_nonneg_left hht hr.le
  rw [mul_add, e1, heightUnit_mul_max_zero g hP] at hh
  set M := max 0 (g.heightUnit * (-500 - (1000 / 3 - g.scaledLogNorm p.2)))
  have hM1 : 0 ≤ M := le_max_left _ _
  have hM₂ : -500 * g.heightUnit - 1000 / 3 * g.heightUnit + logNorm p.2 ≤ M := by
    have := le_max_right 0 (g.heightUnit * (-500 - (1000 / 3 - g.scaledLogNorm p.2))); linarith
  have hx : logNorm p.1 = Real.log ‖p.1‖ := rfl
  have hy : logNorm p.2 = Real.log ‖p.2‖ := rfl
  rcases le_total 0 (Real.log ‖p.2‖) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

lemma neg_log_norm_cutoffOneSub_add_le (g : GluingData) (hP : g.CutoffProfileProperties) (w : ℂ) (h0 : w ≠ 0) (h1 : w ≠ 1) :
    -Real.log ‖cutoffOneSubAtThreePoints w‖ + max 0 (Real.log ‖w‖) ≤ max 0 (-logNorm (localCoordAtOne w)) + 3 := by
  obtain ⟨hs1, hs2⟩ := hP.norm_cutoffOneSub_comparable w h0
  have hw : 0 < ‖w‖ := norm_pos_iff.2 h0
  have h1w : 0 < ‖1 - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm h1))
  have hl2 := log_two_le_one
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpp : Real.log ‖1 - w‖ - Real.log 2 ≤ Real.log ‖cutoffOneSubAtThreePoints w‖ := by
    rw [← Real.log_div h1w.ne' (by norm_num)]; exact Real.log_le_log (by positivity) hs1
  have hm0 := le_max_left 0 (-logNorm (localCoordAtOne w))
  have hm1 := le_max_right 0 (-logNorm (localCoordAtOne w))
  rcases le_total 2 ‖w‖ with hA | hA
  · have hw1 : 1 ≤ ‖w‖ := by linarith
    rw [max_eq_right (Real.log_nonneg hw1)]
    have : ‖w‖ / 2 ≤ ‖1 - w‖ := by
      have := norm_sub_norm_le w 1; rw [norm_sub_rev] at this; simp at this; linarith
    have : Real.log ‖w‖ - Real.log 2 ≤ Real.log ‖1 - w‖ := by
      rw [← Real.log_div hw.ne' (by norm_num)]; exact Real.log_le_log (by positivity) this
    linarith
  · have hlw : max 0 (Real.log ‖w‖) ≤ Real.log 2 := by
      apply max_le hl20.le; exact Real.log_le_log hw (by linarith)
    rcases le_total (1 / 2) ‖1 - w‖ with hB | hB
    · have : Real.log (1 / 2) ≤ Real.log ‖1 - w‖ := Real.log_le_log (by norm_num) hB
      rw [one_div, Real.log_inv] at this
      linarith
    · have hw1 : ‖w + 1‖ ≥ 3 / 2 := by
        have : w + 1 = 2 - (1 - w) := by ring
        rw [this]; have := norm_sub_norm_le (2 : ℂ) (1 - w); simp at this; linarith
      have hX : localCoordAtOne w ≠ 0 := fun h => h1 (by
        rcases div_eq_zero_iff.1 h with h | h
        · have : w - 1 = 0 := by simpa using h
          linear_combination this
        · exfalso; rw [h] at hw1; simp at hw1; linarith)
      have hXn : ‖localCoordAtOne w‖ ≤ 2 * ‖1 - w‖ := by
        unfold localCoordAtOne
        rw [norm_div, norm_mul, div_le_iff₀ (by linarith), norm_sub_rev]
        simp only [Complex.norm_ofNat]
        nlinarith
      have : logNorm (localCoordAtOne w) ≤ Real.log 2 + Real.log ‖1 - w‖ := by
        rw [← Real.log_mul (by norm_num) h1w.ne']
        exact Real.log_le_log (norm_pos_iff.2 hX) hXn
      linarith

lemma horizontalDeck_relativeSize_le_exp_of_height_le (g : GluingData) (hP : g.CutoffProfileProperties) (p : ComplexTwoSpace) (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) (h3 : p.2 ≠ 1)
    (hht : g.scaledLogNorm p.1 + max 0 (-500 - (g.scaledLogNorm (localCoordAtOne p.2) + 1000)) ≤ 2) :
    ‖p.1‖ * g.expNegDepth ^ 3 / ‖cutoffOneSubAtThreePoints p.2‖ * max 1 ‖p.2‖ ≤ Real.exp (-g.depth / 100) := by
  have ha : 0 < ‖p.1‖ := norm_pos_iff.2 h1
  have hw : 0 < ‖p.2‖ := norm_pos_iff.2 h2
  have hM : 0 < max 1 ‖p.2‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hq := expNegDepth_pos g
  have hp : 0 < ‖cutoffOneSubAtThreePoints p.2‖ := norm_pos_iff.2 (hP.cutoffOneSub_ne_zero _ h2 h3)
  have hpos : 0 < ‖p.1‖ * g.expNegDepth ^ 3 / ‖cutoffOneSubAtThreePoints p.2‖ * max 1 ‖p.2‖ := by positivity
  rw [← Real.log_le_iff_le_exp hpos, Real.log_mul (by positivity) hM.ne', Real.log_div (by positivity) hp.ne',
    Real.log_mul ha.ne' (by positivity), Real.log_pow, GluingData.expNegDepth, Real.log_exp, log_max_one _ hw]
  have key := neg_log_norm_cutoffOneSub_add_le g hP p.2 h2 h3
  have hr := heightUnit_pos g hP
  have hr1 := hundred_le_heightUnit g hP
  have e1 := heightUnit_mul_scaledLogNorm g hP p.1
  have e2 := heightUnit_mul_scaledLogNorm g hP (localCoordAtOne p.2)
  have eL := depth_eq g
  have hh := mul_le_mul_of_nonneg_left hht hr.le
  rw [mul_add, e1, heightUnit_mul_max_zero g hP] at hh
  set M := max 0 (g.heightUnit * (-500 - (g.scaledLogNorm (localCoordAtOne p.2) + 1000)))
  have hM1 : 0 ≤ M := le_max_left _ _
  have hM₂ : -1500 * g.heightUnit - logNorm (localCoordAtOne p.2) ≤ M := by
    have := le_max_right 0 (g.heightUnit * (-500 - (g.scaledLogNorm (localCoordAtOne p.2) + 1000))); linarith
  have hx : logNorm p.1 = Real.log ‖p.1‖ := rfl
  push_cast
  rcases le_total 0 (-logNorm (localCoordAtOne p.2)) with h | h
  · rw [max_eq_right h] at key; linarith
  · rw [max_eq_left h] at key; linarith

lemma log_norm_cutoffOneSub_inv_le (g : GluingData) (hP : g.CutoffProfileProperties) (w : ℂ) (h0 : w ≠ 0) (h1 : w ≠ 1) :
    0 < ‖cutoffOneSubAtThreePoints w⁻¹‖ ∧ Real.log ‖cutoffOneSubAtThreePoints w⁻¹‖ ≤ 2 * Real.log 2 + max 0 (-Real.log ‖w‖) := by
  have hi0 : w⁻¹ ≠ 0 := inv_ne_zero h0
  have hi1 : w⁻¹ ≠ 1 := fun h => h1 (inv_eq_one.1 h)
  have hp : 0 < ‖cutoffOneSubAtThreePoints w⁻¹‖ := norm_pos_iff.2 (hP.cutoffOneSub_ne_zero _ hi0 hi1)
  refine ⟨hp, ?_⟩
  have hw : 0 < ‖w‖ := norm_pos_iff.2 h0
  have hs := (hP.norm_cutoffOneSub_comparable _ hi0).2
  have hn : ‖1 - w⁻¹‖ ≤ 1 + ‖w‖⁻¹ := by
    refine (norm_sub_le _ _).trans ?_; simp
  have e4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rcases le_total 1 ‖w‖ with hA | hA
  · have : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA
    have : ‖cutoffOneSubAtThreePoints w⁻¹‖ ≤ 4 := by nlinarith
    have := Real.log_le_log hp this
    have := le_max_left 0 (-Real.log ‖w‖)
    linarith
  · have h1' : 1 ≤ ‖w‖⁻¹ := one_le_inv₀ hw |>.2 hA
    have : ‖cutoffOneSubAtThreePoints w⁻¹‖ ≤ 4 * ‖w‖⁻¹ := by nlinarith
    have := Real.log_le_log hp this
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_inv] at this
    have := le_max_right 0 (-Real.log ‖w‖)
    linarith

lemma horizontalNeg_relativeSize_le_exp_of_height_le (g : GluingData) (hP : g.CutoffProfileProperties) (p : ComplexTwoSpace) (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) (h3 : p.2 ≠ 1)
    (hht : g.scaledLogNorm p.1 + max 0 (-500 - (g.scaledLogNorm p.2 + 1000 / 3)) + max 0 (-500 - (1000 / 3 - g.scaledLogNorm p.2)) ≤ 2) :
    ‖p.1‖ * g.expNegDepth * ‖cutoffOneSubAtThreePoints p.2⁻¹‖ * max 1 ‖p.2‖ ≤ Real.exp (-g.depth / 100) := by
  have ha : 0 < ‖p.1‖ := norm_pos_iff.2 h1
  have hw : 0 < ‖p.2‖ := norm_pos_iff.2 h2
  have hM : 0 < max 1 ‖p.2‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hq := expNegDepth_pos g
  obtain ⟨hp, key⟩ := log_norm_cutoffOneSub_inv_le g hP p.2 h2 h3
  have hpos : 0 < ‖p.1‖ * g.expNegDepth * ‖cutoffOneSubAtThreePoints p.2⁻¹‖ * max 1 ‖p.2‖ := by positivity
  rw [← Real.log_le_iff_le_exp hpos, Real.log_mul (by positivity) hM.ne', Real.log_mul (by positivity) hp.ne',
    Real.log_mul ha.ne' hq.ne', GluingData.expNegDepth, Real.log_exp, log_max_one _ hw]
  have hl2 := log_two_le_one
  have hr := heightUnit_pos g hP
  have hr1 := hundred_le_heightUnit g hP
  have e1 := heightUnit_mul_scaledLogNorm g hP p.1
  have e2 := heightUnit_mul_scaledLogNorm g hP p.2
  have eL := depth_eq g
  have hh := mul_le_mul_of_nonneg_left hht hr.le
  rw [mul_add, mul_add, e1, heightUnit_mul_max_zero g hP, heightUnit_mul_max_zero g hP] at hh
  set M1 := max 0 (g.heightUnit * (-500 - (g.scaledLogNorm p.2 + 1000 / 3)))
  set M₂ := max 0 (g.heightUnit * (-500 - (1000 / 3 - g.scaledLogNorm p.2)))
  have hM1 : 0 ≤ M1 := le_max_left _ _
  have hM₂ : 0 ≤ M₂ := le_max_left _ _
  have hM1' : -2500 / 3 * g.heightUnit - logNorm p.2 ≤ M1 := by
    have := le_max_right 0 (g.heightUnit * (-500 - (g.scaledLogNorm p.2 + 1000 / 3))); linarith
  have hlogNorm_le : -2500 / 3 * g.heightUnit + logNorm p.2 ≤ M₂ := by
    have := le_max_right 0 (g.heightUnit * (-500 - (1000 / 3 - g.scaledLogNorm p.2))); linarith
  have hx : logNorm p.1 = Real.log ‖p.1‖ := rfl
  have hy : logNorm p.2 = Real.log ‖p.2‖ := rfl
  rcases le_total 0 (Real.log ‖p.2‖) with h | h
  · rw [max_eq_right h]; rw [max_eq_left (by linarith)] at key; linarith
  · rw [max_eq_left h]; rw [max_eq_right (by linarith)] at key; linarith

end MonopoleEquations.TruncatedHeightFunction
