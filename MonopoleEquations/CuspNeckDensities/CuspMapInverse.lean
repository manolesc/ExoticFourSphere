import MonopoleEquations.CuspNeckDensities.ParametrizedBaseCharts
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

lemma latticePoint_zero_zero (l : ℝ) : rectangularLatticePoint l 0 0 = 0 := by simp [rectangularLatticePoint]

lemma thousand_le_exp_two_mul {l : ℝ} (hl : 10 < l) : 1000 ≤ Real.exp (2 * l) := by
  have h1 := Real.quadratic_le_exp_of_nonneg (x := l) (by linarith)
  have h2 : Real.exp (2 * l) = Real.exp l * Real.exp l := by rw [← Real.exp_add]; ring_nf
  rw [h2]; nlinarith

lemma exp_neg_two_mul_le_inv_thousand {l : ℝ} (hl : 10 < l) : Real.exp (-(2 * l)) ≤ 1 / 1000 := by
  rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (thousand_le_exp_two_mul hl)

def invLinearFractional (w : ℂ) : ℂ := (1 + w) / (2 * (1 - w))

def cuspMapInverse (l : ℝ) (w : ℂ) : ℂ := twoArtanhHalf (((Real.exp (-(2 * l)) : ℝ) : ℂ) * invLinearFractional w)

def IsFarFromUnitCircle (w : ℂ) : Prop := w ≠ 0 ∧ (‖w‖ ≤ 1 / 2 ∨ 2 ≤ ‖w‖)

lemma IsFarFromUnitCircle.ne_one {w : ℂ} (h : IsFarFromUnitCircle w) : w ≠ 1 := by
  rintro rfl; rcases h.2 with h | h <;> norm_num at h

lemma twistCoordinate_invLinearFractional {w : ℂ} (hw : w ≠ 1) : twistCoordinate (invLinearFractional w) = w := by
  have h1 : (1 - w) ≠ 0 := sub_ne_zero.mpr (Ne.symm hw)
  unfold twistCoordinate invLinearFractional
  have h2 : (2 : ℂ) * ((1 + w) / (2 * (1 - w))) + 1 = 2 / (1 - w) := by field_simp; ring
  have h3 : (2 : ℂ) * ((1 + w) / (2 * (1 - w))) - 1 = 2 * w / (1 - w) := by field_simp; ring
  rw [h2, h3]; field_simp

lemma norm_invLinearFractional_le {w : ℂ} (h : IsFarFromUnitCircle w) : ‖invLinearFractional w‖ ≤ 3 / 2 := by
  have h1 : (1 - w) ≠ 0 := sub_ne_zero.mpr (Ne.symm h.ne_one)
  unfold invLinearFractional
  rw [norm_div, norm_mul, div_le_iff₀ (mul_pos (by norm_num) (norm_pos_iff.mpr h1))]
  have ha : ‖1 + w‖ ≤ 1 + ‖w‖ := by simpa using norm_add_le (1 : ℂ) w
  have hb : |‖(1:ℂ)‖ - ‖w‖| ≤ ‖1 - w‖ := abs_norm_sub_norm_le 1 w
  rw [norm_one] at hb
  have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h2]
  rcases h.2 with h | h
  · have : 1 - ‖w‖ ≤ ‖1 - w‖ := (le_abs_self _).trans hb
    nlinarith
  · have : ‖w‖ - 1 ≤ ‖1 - w‖ := by have := neg_le_abs (1 - ‖w‖); linarith
    nlinarith

lemma invLinearFractional_ne_half {w : ℂ} (h : IsFarFromUnitCircle w) : invLinearFractional w ≠ 1 / 2 ∧ invLinearFractional w ≠ -(1 / 2) := by
  have h1 : (1 - w) ≠ 0 := sub_ne_zero.mpr (Ne.symm h.ne_one)
  unfold invLinearFractional
  constructor
  · intro e; rw [div_eq_iff (mul_ne_zero two_ne_zero h1)] at e
    apply h.1; linear_combination e / 2
  · intro e; rw [div_eq_iff (mul_ne_zero two_ne_zero h1)] at e
    have : (2 : ℂ) = 0 := by linear_combination e
    norm_num at this

lemma norm_exp_neg_two_mul_smul_invLinearFractional_le {l : ℝ} {w : ℂ} (hl : 10 < l) (h : IsFarFromUnitCircle w) :
    ‖(((Real.exp (-(2 * l)) : ℝ) : ℂ) * invLinearFractional w)‖ ≤ 3 / 2000 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 := exp_neg_two_mul_le_inv_thousand hl; have h2 := norm_invLinearFractional_le h
  calc Real.exp (-(2 * l)) * ‖invLinearFractional w‖ ≤ 1 / 1000 * (3 / 2) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    _ = 3 / 2000 := by norm_num

lemma exp_two_mul_mul_exp_neg_two_mul_mul (l : ℝ) (ζ : ℂ) : ((Real.exp (2 * l) : ℝ) : ℂ) * (((Real.exp (-(2 * l)) : ℝ) : ℂ) * ζ) = ζ := by
  rw [← mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one, one_mul]

section
variable [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold]

lemma latticeReduce_of_norm_lt_two {l : ℝ} (hl : 4 ≤ l) {z : ℂ} (h : ‖z‖ < 2) : latticeReduce l z = z := by
  have := (((Fact.out : TwoArtanhHalfProperties).abs_re_le_abs_im_le_reduce l hl z).2.2 0 0).2.2.2 (by rwa [latticePoint_zero_zero, sub_zero])
  simp [latticeReduce, this.1, this.2, latticePoint_zero_zero]

lemma eq_zero_of_norm_latticePoint_lt_two {l : ℝ} (hl : 4 ≤ l) {j k : ℤ} (h : ‖rectangularLatticePoint l j k‖ < 2) : j = 0 ∧ k = 0 := by
  have := (((Fact.out : TwoArtanhHalfProperties).abs_re_le_abs_im_le_reduce l hl 0).2.2 j k).2.2.2 (by rwa [zero_sub, norm_neg])
  simp [realLatticeIndex, imagLatticeIndex] at this; exact ⟨this.1.symm, this.2.symm⟩

variable {l : ℝ} {w : ℂ}

lemma localCoordAtOne_exp_cuspMapInverse (hl : 10 < l) (h : IsFarFromUnitCircle w) : localCoordAtOne (exp (cuspMapInverse l w)) = ((Real.exp (-(2 * l)) : ℝ) : ℂ) * invLinearFractional w :=
  ((Fact.out : TwoArtanhHalfProperties).localCoord_exp_twoArtanhHalf _ (by have := norm_exp_neg_two_mul_smul_invLinearFractional_le hl h; linarith)).1

lemma norm_cuspMapInverse_lt (hl : 10 < l) (h : IsFarFromUnitCircle w) : ‖cuspMapInverse l w‖ < 1 / 400 := by
  have := ((Fact.out : TwoArtanhHalfProperties).norm_twoArtanhHalf_bounds _ (by have := norm_exp_neg_two_mul_smul_invLinearFractional_le hl h; linarith)).2
  have := norm_exp_neg_two_mul_smul_invLinearFractional_le hl h
  unfold cuspMapInverse; linarith

lemma twistCoordOfLog_cuspMapInverse (hl : 10 < l) (h : IsFarFromUnitCircle w) : twistCoordOfLog l (cuspMapInverse l w) = w := by
  unfold twistCoordOfLog; rw [localCoordAtOne_exp_cuspMapInverse hl h, exp_two_mul_mul_exp_neg_two_mul_mul, twistCoordinate_invLinearFractional h.ne_one]

lemma cuspMapInverse_ne_puncturePos (hl : 10 < l) (h : IsFarFromUnitCircle w) : cuspMapInverse l w ≠ puncturePos l ∧ cuspMapInverse l w ≠ -puncturePos l := by
  have P := (Fact.out : PunctureEstimatesHold) l hl
  have e0 : ((Real.exp (-(2 * l)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  constructor
  · intro e
    have := localCoordAtOne_exp_cuspMapInverse hl h; rw [e, P.localCoordAtOne_exp_puncturePos.1] at this
    apply (invLinearFractional_ne_half h).1
    apply mul_left_cancel₀ e0; rw [← this]; push_cast; ring
  · intro e
    have := localCoordAtOne_exp_cuspMapInverse hl h; rw [e, P.localCoordAtOne_exp_puncturePos.2] at this
    apply (invLinearFractional_ne_half h).2
    apply mul_left_cancel₀ e0; rw [← this]; push_cast; ring

lemma cuspMapInverse_mem_offPunctures (hl : 10 < l) (h : IsFarFromUnitCircle w) : cuspMapInverse l w ∈ offPunctures l := by
  have := norm_cuspMapInverse_lt hl h
  have hr := latticeReduce_of_norm_lt_two (l := l) (by linarith) (z := cuspMapInverse l w) (by linarith)
  exact ⟨by rw [hr]; exact (cuspMapInverse_ne_puncturePos hl h).1, by rw [hr]; exact (cuspMapInverse_ne_puncturePos hl h).2⟩

lemma analyticAt_invLinearFractional (h : IsFarFromUnitCircle w) : AnalyticAt ℂ invLinearFractional w := by
  have h1 : (2 * (1 - w)) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr (Ne.symm h.ne_one))
  exact (analyticAt_const.add analyticAt_id).div (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)) h1

lemma analyticAt_cuspMapInverse (hl : 10 < l) (h : IsFarFromUnitCircle w) : AnalyticAt ℂ (cuspMapInverse l) w := by
  have ha := ((Fact.out : TwoArtanhHalfProperties).localCoord_exp_twoArtanhHalf _ (by have := norm_exp_neg_two_mul_smul_invLinearFractional_le hl h; linarith)).2.1
  have hf : AnalyticAt ℂ (fun w => ((Real.exp (-(2 * l)) : ℝ) : ℂ) * invLinearFractional w) w :=
    (analyticAt_const (v := ((Real.exp (-(2 * l)) : ℝ) : ℂ))).fun_mul (analyticAt_invLinearFractional h)
  exact AnalyticAt.comp (g := twoArtanhHalf) (f := fun w => ((Real.exp (-(2 * l)) : ℝ) : ℂ) * invLinearFractional w) ha hf

lemma re_invLinearFractional_pos_iff (h : IsFarFromUnitCircle w) : (0 < (invLinearFractional w).re ↔ ‖w‖ < 1) := by
  have h1 : (1 - w) ≠ 0 := sub_ne_zero.mpr (Ne.symm h.ne_one)
  have hn : 0 < normSq (2 * (1 - w)) := normSq_pos.mpr (mul_ne_zero two_ne_zero h1)
  unfold invLinearFractional
  rw [Complex.div_re]
  have e : (1 + w).re * (2 * (1 - w)).re / normSq (2 * (1 - w)) + (1 + w).im * (2 * (1 - w)).im / normSq (2 * (1 - w))
      = 2 * (1 - (w.re ^ 2 + w.im ^ 2)) / normSq (2 * (1 - w)) := by
    simp; ring
  rw [e, div_pos_iff_of_pos_right hn]
  have hw : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [← Complex.normSq_eq_norm_sq, normSq_apply]; ring
  constructor
  · intro h2; have : ‖w‖ ^ 2 < 1 := by nlinarith
    nlinarith [norm_nonneg w]
  · intro h2; have : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    nlinarith

lemma re_cuspMapInverse_pos_iff (hl : 10 < l) (h : IsFarFromUnitCircle w) : (0 < (cuspMapInverse l w).re ↔ ‖w‖ < 1) := by
  have := ((Fact.out : TwoArtanhHalfProperties).map_neg_map_conj_re_pos_iff _ (by have := norm_exp_neg_two_mul_smul_invLinearFractional_le hl h; linarith)).2.2
  unfold cuspMapInverse; rw [← this, ← re_invLinearFractional_pos_iff h, re_ofReal_mul]
  exact ⟨fun h => pos_of_mul_pos_right h (Real.exp_pos _).le, fun h => mul_pos (Real.exp_pos _) h⟩

end

lemma triangularEndDepthSum_horizontalNeg (c : ConstantChoice) (w : ℂ) : c.triangularEndDepthSum .horizontalNeg w = smoothRamp c.initialDepth (-2 * logNorm w) + smoothRamp c.initialDepth (2 * logNorm w) := by
  simp [ConstantChoice.triangularEndDepthSum, ConstantChoice.neighbourDepth, cornerInTriangle, endDepth, isVertical, Fin.sum_univ_three]
lemma logNorm_conj (w : ℂ) : logNorm (conj w) = logNorm w := by simp [logNorm]
lemma rampedDepthCorrection_horizontalNeg (a : ℝ) (w : ℂ) : rampedDepthCorrection a .horizontalNeg w = -smoothRamp a (2 * logNorm w) / 2 := by simp [rampedDepthCorrection, isVertical, endDepth]
lemma smoothRamp_of_le {a s : ℝ} (h : s ≤ a) : smoothRamp a s = 0 := by
  simp [smoothRamp, Real.smoothTransition.zero_of_nonpos (by linarith : s - a ≤ 0)]
lemma smoothRamp_of_add_one_le {a s : ℝ} (h : a + 1 ≤ s) : smoothRamp a s = s := by
  simp [smoothRamp, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ s - a)]
lemma smoothCutoff_of_le_one {t : ℝ} (h : t ≤ 1) : smoothCutoff t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
lemma smoothCutoff_of_two_le {t : ℝ} (h : 2 ≤ t) : smoothCutoff t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

lemma cutoffOneSub_of_hundred_le_norm {w : ℂ} (h : 100 ≤ ‖w‖) : cutoffOneSubAtThreePoints w = -w := by
  have hn : normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
  have h1 : 99 ≤ ‖w - 1‖ := by have := norm_sub_norm_le w 1; rw [norm_one] at this; linarith
  have hn1 : normSq (w - 1) = ‖w - 1‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have c1 : smoothCutoff (1 / (cutoffRadius ^ 2 * normSq w)) = 1 := smoothCutoff_of_le_one (by
    rw [hn, cutoffRadius, div_le_one (by positivity)]; nlinarith)
  have c2 : smoothCutoff (normSq w / cutoffRadius ^ 2) = 0 := smoothCutoff_of_two_le (by
    rw [hn, cutoffRadius, le_div_iff₀ (by positivity)]; nlinarith)
  have c3 : smoothCutoff (normSq (w - 1) / cutoffRadius ^ 2) = 0 := smoothCutoff_of_two_le (by
    rw [hn1, cutoffRadius, le_div_iff₀ (by positivity)]; nlinarith)
  simp only [cutoffOneSubAtThreePoints]; rw [c1, c2, c3]; simp

lemma cutoffOneSub_of_norm_le {w : ℂ} (h0 : w ≠ 0) (h : ‖w‖ ≤ 1 / 200) : cutoffOneSubAtThreePoints w = 1 := by
  have hn : normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr h0
  have h1 : 199 / 200 ≤ ‖w - 1‖ := by
    have := norm_sub_norm_le 1 w; rw [norm_one, norm_sub_rev] at this; linarith
  have hn1 : normSq (w - 1) = ‖w - 1‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have c1 : smoothCutoff (1 / (cutoffRadius ^ 2 * normSq w)) = 0 := smoothCutoff_of_two_le (by
    rw [hn, cutoffRadius, le_div_iff₀ (by positivity)]; nlinarith)
  have c2 : smoothCutoff (normSq w / cutoffRadius ^ 2) = 1 := smoothCutoff_of_le_one (by
    rw [hn, cutoffRadius, div_le_one (by positivity)]; nlinarith)
  have c3 : smoothCutoff (normSq (w - 1) / cutoffRadius ^ 2) = 0 := smoothCutoff_of_two_le (by
    rw [hn1, cutoffRadius, le_div_iff₀ (by positivity)]; nlinarith)
  simp only [cutoffOneSubAtThreePoints]; rw [c1, c2, c3]; simp

lemma radialTwist_of_le_neg_two (t : TwistFunctions) {s : ℝ} (h : s ≤ -2) : t.radialTwist s = π / 2 := by
  have := t.radialTwist_neg (-s); rw [neg_neg, t.radialTwist_eq_neg_pi_div_two (-s) (by linarith)] at this; linarith
end MonopoleEquations.CuspCharts
