import MonopoleEquations.ControlledCharts.GluedFrameCarrying
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.TubeDepthBounds

lemma smoothStep_of_nonpos {x : ℝ} (h : x ≤ 0) : smoothStep x = 0 := Real.smoothTransition.zero_of_nonpos h
lemma smoothStep_of_one_le {x : ℝ} (h : 1 ≤ x) : smoothStep x = 1 := Real.smoothTransition.one_of_one_le h
lemma smoothRamp_eq_zero_of_le {a s : ℝ} (h : s ≤ a) : smoothRamp a s = 0 := by
  simp [smoothRamp, smoothStep_of_nonpos (by linarith : s - a ≤ 0)]
lemma smoothRamp_eq_self_of_add_one_le {a s : ℝ} (h : a + 1 ≤ s) : smoothRamp a s = s := by
  simp [smoothRamp, smoothStep_of_one_le (by linarith : 1 ≤ s - a)]
lemma smoothRamp_nonneg {a s : ℝ} (ha : 0 ≤ a) : 0 ≤ smoothRamp a s := by
  rcases le_or_gt s a with h | h
  · rw [smoothRamp_eq_zero_of_le h]
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
lemma smoothRamp_le_max {a s : ℝ} (ha : 0 ≤ a) : smoothRamp a s ≤ max s 0 := by
  rcases le_or_gt s a with h | h
  · rw [smoothRamp_eq_zero_of_le h]; exact le_max_right _ _
  · unfold smoothRamp
    calc s * smoothStep (s - a) ≤ s * 1 :=
          mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (by linarith)
      _ ≤ max s 0 := by rw [mul_one]; exact le_max_left _ _
lemma smoothRamp_eq_smoothRamp_four (s : ℝ) : smoothRampFromFour s = smoothRamp 4 s := rfl
lemma smoothRamp_sub_smoothRamp_le {a b s : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : smoothRamp a s - smoothRamp b s ≤ b + 1 ∧ smoothRamp b s - smoothRamp a s ≤ b + 1 := by
  have hb : 0 ≤ b := le_trans ha hab
  rcases le_or_gt (b + 1) s with h | h
  · rw [smoothRamp_eq_self_of_add_one_le h, smoothRamp_eq_self_of_add_one_le (by linarith)]; constructor <;> linarith
  · have l1 := smoothRamp_le_max (s := s) ha; have l2 := smoothRamp_le_max (s := s) hb
    have n1 := smoothRamp_nonneg (s := s) ha; have n2 := smoothRamp_nonneg (s := s) hb
    have : max s 0 ≤ b + 1 := max_le h.le (by linarith)
    constructor <;> linarith

lemma logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  unfold logNorm; rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 ha) (norm_ne_zero_iff.2 hb)]
lemma logNorm_ofReal {r : ℝ} (hr : 0 < r) : logNorm (r : ℂ) = Real.log r := by
  unfold logNorm; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
lemma logNorm_mul_ofReal {z : ℂ} (hz : z ≠ 0) {r : ℝ} (hr : 0 < r) : logNorm (z * (r : ℂ)) = logNorm z + Real.log r := by
  rw [logNorm_mul hz (Complex.ofReal_ne_zero.2 hr.ne'), logNorm_ofReal hr]
lemma logNorm_mul_exp_mul_I (z : ℂ) (x : ℝ) : logNorm (z * Complex.exp (x * Complex.I)) = logNorm z := by
  unfold logNorm; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
lemma logNorm_mul_exp_neg_mul_I (z : ℂ) (x : ℝ) : logNorm (z * Complex.exp (-(x : ℂ) * Complex.I)) = logNorm z := by
  rw [← Complex.ofReal_neg]; exact logNorm_mul_exp_mul_I z (-x)
lemma logNorm_inv (z : ℂ) : logNorm z⁻¹ = -logNorm z := by
  unfold logNorm; rw [norm_inv, Real.log_inv]
lemma logNorm_neg (z : ℂ) : logNorm (-z) = logNorm z := by
  unfold logNorm; rw [norm_neg]
lemma log_expNegDepth (g : GluingData) : Real.log g.expNegDepth = -g.depth := by unfold GluingData.expNegDepth; rw [Real.log_exp]

section
variable (g : GluingData) (c : ConstantChoice)

lemma triangularEndDepthSum_vertical_eq (D : TubeFace) (hD : D = .vertical ∨ D = .verticalDeck ∨ D = .verticalInv) (w : ℂ) :
    c.triangularEndDepthSum D w = smoothRamp c.initialDepth (-logNorm (transitionAtZero w)) + smoothRamp c.initialDepth (-logNorm (localCoordAtOne w)) := by
  rcases hD with rfl | rfl | rfl <;> simp [ConstantChoice.triangularEndDepthSum, ConstantChoice.neighbourDepth, Fin.sum_univ_three, cornerInTriangle, endDepth, isVertical]
lemma triangularEndDepthSum_verticalInvDeck_eq (w : ℂ) : c.triangularEndDepthSum .verticalInvDeck w = smoothRamp c.initialDepth (-logNorm (transitionAtInfinity w)) + smoothRamp c.initialDepth (-logNorm (localCoordAtOne w)) := by
  simp [ConstantChoice.triangularEndDepthSum, ConstantChoice.neighbourDepth, Fin.sum_univ_three, cornerInTriangle, endDepth, isVertical]
lemma triangularEndDepthSum_horizontal_eq (D : TubeFace) (hD : D = .horizontal ∨ D = .horizontalNegDeck) (w : ℂ) : c.triangularEndDepthSum D w = smoothRamp c.initialDepth (2 * logNorm w) := by
  rcases hD with rfl | rfl <;> simp [ConstantChoice.triangularEndDepthSum, ConstantChoice.neighbourDepth, Fin.sum_univ_three, cornerInTriangle, endDepth, isVertical]
lemma triangularEndDepthSum_horizontalNeg_eq (w : ℂ) : c.triangularEndDepthSum .horizontalNeg w = smoothRamp c.initialDepth (-2 * logNorm w) + smoothRamp c.initialDepth (2 * logNorm w) := by
  simp [ConstantChoice.triangularEndDepthSum, ConstantChoice.neighbourDepth, Fin.sum_univ_three, cornerInTriangle, endDepth, isVertical]

lemma tubeLogWeight_fromNormalized_vertical (s : ℝ) (D : TubeFace) (hD : D = .vertical ∨ D = .verticalDeck ∨ D = .verticalInv) (P : ComplexTwoSpace) (h1 : P.1 ≠ 0) :
    tubeLogWeight s D (g.fromNormalized D P) = 2 * (-logNorm P.1 + g.depth / 2 + neckProfileAtZero P.2) - smoothRamp s (-logNorm (localCoordAtOne P.2)) := by
  have e : ∀ x : ℝ, logNorm (P.1 * (Real.exp x : ℂ)) = logNorm P.1 + x := fun x => by
    rw [logNorm_mul_ofReal h1 (Real.exp_pos x), Real.log_exp]
  rcases hD with rfl | rfl | rfl <;> simp only [GluingData.fromNormalized, tubeLogWeight, faceMultiplicity, rampedDepthCorrection, endDepth, isVertical, e] <;> simp <;> ring
lemma tubeLogWeight_fromNormalized_verticalInvDeck (s : ℝ) (P : ComplexTwoSpace) (h1 : P.1 ≠ 0) :
    tubeLogWeight s .verticalInvDeck (g.fromNormalized .verticalInvDeck P) = 2 * (-logNorm P.1 + g.depth / 2 + neckProfileAtInfinity P.2) - smoothRamp s (-logNorm (localCoordAtOne P.2)) := by
  have e : ∀ x : ℝ, logNorm (P.1 * (Real.exp x : ℂ)) = logNorm P.1 + x := fun x => by
    rw [logNorm_mul_ofReal h1 (Real.exp_pos x), Real.log_exp]
  simp only [GluingData.fromNormalized, tubeLogWeight, faceMultiplicity, rampedDepthCorrection, endDepth, isVertical, e]; simp; ring
lemma tubeLogWeight_fromNormalized_horizontal (s : ℝ) (D : TubeFace) (hD : D = .horizontal ∨ D = .horizontalNegDeck) (P : ComplexTwoSpace) (h1 : P.1 ≠ 0) :
    tubeLogWeight s D (g.fromNormalized D P) = g.depth - logNorm P.1 - smoothRamp s (2 * logNorm P.2) / 2 := by
  have e : logNorm (P.1 * (g.expNegDepth : ℂ)) = logNorm P.1 - g.depth := by
    rw [logNorm_mul_ofReal h1 (by unfold GluingData.expNegDepth; exact Real.exp_pos _), log_expNegDepth]; ring
  rcases hD with rfl | rfl <;> simp only [GluingData.fromNormalized, tubeLogWeight, faceMultiplicity, rampedDepthCorrection, endDepth, isVertical, e] <;> simp <;> ring
end

section
variable (g : GluingData) (c : ConstantChoice)

lemma two_mul_tubeLogWeight_add_le_vertical (hs : 4 ≤ c.initialDepth) (D : TubeFace) (hD : D = .vertical ∨ D = .verticalDeck ∨ D = .verticalInv) (P : ComplexTwoSpace) (h1 : P.1 ≠ 0) :
    2 * tubeLogWeight c.initialDepth D (g.fromNormalized D P) + c.triangularEndDepthSum D (g.fromNormalized D P).2 ≤ 2 * g.depth - 2 * faceMultiplicity D * logNorm P.1 + 2 * (c.initialDepth + 1) := by
  have e2 : (g.fromNormalized D P).2 = P.2 := by rcases hD with rfl | rfl | rfl <;> rfl
  have hm : faceMultiplicity D = 2 := by rcases hD with rfl | rfl | rfl <;> rfl
  rw [tubeLogWeight_fromNormalized_vertical g _ _ hD P h1, e2, triangularEndDepthSum_vertical_eq c _ hD, hm]
  have d1 := smoothRamp_sub_smoothRamp_le (s := -logNorm (localCoordAtOne P.2)) (by norm_num : (0:ℝ) ≤ 4) hs
  have d2 := smoothRamp_sub_smoothRamp_le (s := -logNorm (transitionAtZero P.2)) (by norm_num : (0:ℝ) ≤ 4) hs
  simp only [neckProfileAtZero, smoothRamp_eq_smoothRamp_four]
  linarith [d1.1, d2.2]
lemma two_mul_tubeLogWeight_add_le_verticalInvDeck (hs : 4 ≤ c.initialDepth) (P : ComplexTwoSpace) (h1 : P.1 ≠ 0) :
    2 * tubeLogWeight c.initialDepth .verticalInvDeck (g.fromNormalized .verticalInvDeck P) + c.triangularEndDepthSum .verticalInvDeck (g.fromNormalized .verticalInvDeck P).2 ≤
      2 * g.depth - 2 * faceMultiplicity .verticalInvDeck * logNorm P.1 + 2 * (c.initialDepth + 1) := by
  have e2 : (g.fromNormalized .verticalInvDeck P).2 = P.2 := rfl
  have hm : faceMultiplicity .verticalInvDeck = 2 := rfl
  rw [tubeLogWeight_fromNormalized_verticalInvDeck g _ P h1, e2, triangularEndDepthSum_verticalInvDeck_eq c, hm]
  have d1 := smoothRamp_sub_smoothRamp_le (s := -logNorm (localCoordAtOne P.2)) (by norm_num : (0:ℝ) ≤ 4) hs
  have d2 := smoothRamp_sub_smoothRamp_le (s := -logNorm (transitionAtInfinity P.2)) (by norm_num : (0:ℝ) ≤ 4) hs
  simp only [neckProfileAtInfinity, smoothRamp_eq_smoothRamp_four]
  linarith [d1.1, d2.2]
lemma two_mul_tubeLogWeight_add_eq_horizontal (D : TubeFace) (hD : D = .horizontal ∨ D = .horizontalNegDeck) (P : ComplexTwoSpace) (h1 : P.1 ≠ 0) :
    2 * tubeLogWeight c.initialDepth D (g.fromNormalized D P) + c.triangularEndDepthSum D (g.fromNormalized D P).2 = 2 * g.depth - 2 * faceMultiplicity D * logNorm P.1 := by
  have e2 : (g.fromNormalized D P).2 = P.2 := by rcases hD with rfl | rfl <;> rfl
  have hm : faceMultiplicity D = 1 := by rcases hD with rfl | rfl <;> rfl
  rw [tubeLogWeight_fromNormalized_horizontal g _ _ hD P h1, e2, triangularEndDepthSum_horizontal_eq c _ hD, hm]; ring

lemma tubeLogWeight_add_triangularEndDepthSum_le (hs : 4 ≤ c.initialDepth) (D : TubeFace) (h13 : D ≠ .horizontalNeg) (h23 : D ≠ .horizontalDeck) (P : ComplexTwoSpace) (h1 : P.1 ≠ 0) :
    2 * tubeLogWeight c.initialDepth D (g.fromNormalized D P) + c.triangularEndDepthSum D (g.fromNormalized D P).2 ≤ 2 * g.depth - 2 * faceMultiplicity D * logNorm P.1 + 2 * (c.initialDepth + 1) := by
  have hs0 : (0 : ℝ) ≤ c.initialDepth + 1 := by linarith
  cases D
  · exact two_mul_tubeLogWeight_add_le_vertical g c hs _ (Or.inl rfl) P h1
  · exact two_mul_tubeLogWeight_add_le_vertical g c hs _ (Or.inr (Or.inl rfl)) P h1
  · exact two_mul_tubeLogWeight_add_le_vertical g c hs _ (Or.inr (Or.inr rfl)) P h1
  · exact two_mul_tubeLogWeight_add_le_verticalInvDeck g c hs P h1
  · rw [two_mul_tubeLogWeight_add_eq_horizontal g c _ (Or.inl rfl) P h1]; linarith
  · exact absurd rfl h23
  · exact absurd rfl h13
  · rw [two_mul_tubeLogWeight_add_eq_horizontal g c _ (Or.inr rfl) P h1]; linarith

lemma two_hundred_one_le_exp_two_hundred : (201 : ℝ) ≤ Real.exp 200 := by linarith [Real.add_one_le_exp (200 : ℝ)]

lemma tubeLogWeight_add_triangularEndDepthSum_le_of_horizontalNeg (hpp : g.CutoffProfileProperties) (hs : 400 ≤ c.initialDepth) (P : ComplexTwoSpace) (h1 : P.1 ≠ 0) (h2 : P.2 ≠ 0)
    (ht : 0 < smoothRamp c.initialDepth (2 * logNorm P.2) ∨ 0 < smoothRamp c.initialDepth (-2 * logNorm P.2)) :
    2 * tubeLogWeight c.initialDepth .horizontalNeg (g.fromNormalized .horizontalNeg P) + c.triangularEndDepthSum .horizontalNeg (g.fromNormalized .horizontalNeg P).2 ≤ 2 * g.depth - 2 * logNorm P.1 := by
  have hr : ∀ p : ComplexTwoSpace, tubeLogWeight c.initialDepth .horizontalNeg p = -logNorm p.1 - smoothRamp c.initialDepth (2 * logNorm p.2) / 2 := fun p => by
    simp [tubeLogWeight, faceMultiplicity, rampedDepthCorrection, endDepth, isVertical]; ring
  have e2 : logNorm (g.fromNormalized .horizontalNeg P).2 = logNorm P.2 := by simp only [GluingData.fromNormalized]; exact logNorm_mul_exp_neg_mul_I _ _
  have hq : (0 : ℝ) < g.expNegDepth := by unfold GluingData.expNegDepth; exact Real.exp_pos _
  have e1 : ∀ b : ℂ, b ≠ 0 → cutoffOneSubAtThreePoints P.2⁻¹ = b → logNorm (g.fromNormalized .horizontalNeg P).1 = logNorm P.1 - g.depth + logNorm b := by
    intro b hb hpb
    simp only [GluingData.fromNormalized]
    rw [logNorm_mul_exp_neg_mul_I, hpb, logNorm_mul (mul_ne_zero h1 (Complex.ofReal_ne_zero.2 hq.ne')) hb,
      logNorm_mul_ofReal h1 hq, log_expNegDepth]; ring
  have hn : 0 < ‖P.2‖ := norm_pos_iff.2 h2
  rw [hr, triangularEndDepthSum_horizontalNeg_eq, e2]
  rcases ht with ht | ht
  · have hl : c.initialDepth < 2 * logNorm P.2 := by
      by_contra hc; rw [smoothRamp_eq_zero_of_le (not_lt.1 hc)] at ht; exact lt_irrefl _ ht
    have hw : Real.exp 200 < ‖P.2‖ := by
      rw [← Real.exp_log hn]; exact Real.exp_lt_exp.2 (by unfold logNorm at hl; linarith)
    have hpp1 : cutoffOneSubAtThreePoints P.2⁻¹ = 1 := hpp.cutoffOneSub_eq_one_of_norm_le _ (inv_ne_zero h2) (by
      rw [norm_inv, cutoffRadius]; rw [inv_le_comm₀ hn (by norm_num)]; linarith [two_hundred_one_le_exp_two_hundred])
    rw [e1 1 one_ne_zero hpp1, smoothRamp_eq_zero_of_le (s := -2 * logNorm P.2) (by linarith)]
    simp [logNorm]; linarith
  · have hl : c.initialDepth < -2 * logNorm P.2 := by
      by_contra hc; rw [smoothRamp_eq_zero_of_le (not_lt.1 hc)] at ht; exact lt_irrefl _ ht
    have hw : ‖P.2‖ < Real.exp (-200) := by
      rw [← Real.exp_log hn]; exact Real.exp_lt_exp.2 (by unfold logNorm at hl; linarith)
    have hpp1 : cutoffOneSubAtThreePoints P.2⁻¹ = -P.2⁻¹ := hpp.cutoffOneSub_eq_neg_of_le_norm _ (by
      have hexp_le : Real.exp (-200) ≤ 1 / 100 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [two_hundred_one_le_exp_two_hundred]
      rw [norm_inv, cutoffRadius]; exact inv_anti₀ hn (by linarith))
    rw [e1 _ (neg_ne_zero.2 (inv_ne_zero h2)) hpp1, logNorm_neg, logNorm_inv,
      smoothRamp_eq_zero_of_le (s := 2 * logNorm P.2) (by linarith)]
    have := smoothRamp_le_max (s := -2 * logNorm P.2) (by linarith : (0 : ℝ) ≤ c.initialDepth)
    rw [max_eq_left (by linarith)] at this
    linarith
end

end MonopoleEquations.TubeDepthBounds
