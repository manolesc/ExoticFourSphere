import MonopoleEquations.CuspNeckDensities.ComplexCoordinateLocalForm
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LatticeTransplantCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

lemma triangularEndDepthSum_horizontalNeg (c : ConstantChoice) (w : ℂ) : c.triangularEndDepthSum .horizontalNeg w = smoothRamp c.initialDepth (-2 * logNorm w) + smoothRamp c.initialDepth (2 * logNorm w) := by
  simp [ConstantChoice.triangularEndDepthSum, ConstantChoice.neighbourDepth, endDepth, cornerInTriangle, isVertical, Fin.sum_univ_three]

lemma logNorm_conj (w : ℂ) : logNorm (conj w) = logNorm w := by simp [logNorm]

lemma triangularEndDepthSum_horizontalNeg_conj_eq_zero {c : ConstantChoice} (hs : 20 ≤ c.initialDepth) {w : ℂ} (h : |logNorm w| ≤ 1) : c.triangularEndDepthSum .horizontalNeg (conj w) = 0 := by
  rw [triangularEndDepthSum_horizontalNeg, logNorm_conj]
  have h' := abs_le.1 h
  simp only [smoothRamp, smoothStep_eq_zero_of_nonpos (by linarith : -2 * logNorm w - c.initialDepth ≤ 0), smoothStep_eq_zero_of_nonpos (by linarith : 2 * logNorm w - c.initialDepth ≤ 0),
    mul_zero, add_zero]

lemma triangularEndDepthSum_horizontalNeg_conj_congr (c : ConstantChoice) {w w' : ℂ} (h : logNorm w = logNorm w') : c.triangularEndDepthSum .horizontalNeg (conj w) = c.triangularEndDepthSum .horizontalNeg (conj w') := by
  rw [triangularEndDepthSum_horizontalNeg, triangularEndDepthSum_horizontalNeg, logNorm_conj, logNorm_conj, h]

lemma logNorm_radialTwistMap (P : LengthIndependentData) (a : ℝ) (v : ℂ) : logNorm (P.radialTwistMap a v) = logNorm v := by
  rw [LengthIndependentData.radialTwistMap, logNorm, logNorm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma abs_logNorm_twistCoordinate_le_one {η : ℂ} (h : 3 ≤ ‖η‖) : |logNorm (twistCoordinate η)| ≤ 1 := by
  have n1 : 2 * ‖η‖ - 1 ≤ ‖2 * η - 1‖ := by
    have := norm_sub_norm_le (2 * η) 1; rw [norm_mul] at this; simp at this; linarith
  have n2 : ‖2 * η - 1‖ ≤ 2 * ‖η‖ + 1 := by
    have := norm_sub_le (2 * η) 1; rw [norm_mul] at this; simp at this; linarith
  have n3 : 2 * ‖η‖ - 1 ≤ ‖2 * η + 1‖ := by
    have := norm_sub_norm_le (2 * η) (-1); rw [norm_mul, sub_neg_eq_add] at this; simp at this; linarith
  have n4 : ‖2 * η + 1‖ ≤ 2 * ‖η‖ + 1 := by
    have := norm_add_le (2 * η) 1; rw [norm_mul] at this; simp at this; linarith
  have hb : 0 < ‖2 * η + 1‖ := by linarith
  have ha : 0 < ‖2 * η - 1‖ := by linarith
  have he := Real.exp_one_gt_d9
  have hq : 0 < ‖2 * η - 1‖ / ‖2 * η + 1‖ := div_pos ha hb
  simp only [logNorm, twistCoordinate, norm_div]
  rw [abs_le]; constructor
  · rw [Real.le_log_iff_exp_le hq, Real.exp_neg, le_div_iff₀ hb]
    have : (Real.exp 1)⁻¹ ≤ 10 / 27 := by
      rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    nlinarith
  · rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hb]; nlinarith

lemma exp_mul_scaledBubbleTwist (t : TwistFunctions) (l a : ℝ) (ζ : ℂ) :
    ((Real.exp (2 * l) : ℝ) : ℂ) * scaledBubbleTwist t.radialTwist l a ζ = bubbleTwist t.radialTwist a (Real.exp (2 * l) * ζ) := by
  rw [scaledBubbleTwist_eq, ← mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one, one_mul]

section
variable [Fact ModulusTransitionPropertiesHold] [Fact BubbleTwistProperties] [Fact LatticeTransplantSmoothFamily] [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold]

lemma twistCoordOfLog_twistedCoordinate (P : LengthIndependentData) (h : P.IsAdmissible) {l : ℝ} (hl : 10 < l) (a : ℝ) {x : ℂ} (hx : ‖x‖ < 1) :
    twistCoordOfLog l (P.twistedCoordinate l a x) = P.radialTwistMap a (twistCoordOfLog l (P.modulusChange P.baseModulus l x)) := by
  have hN := (Fact.out : ModulusTransitionPropertiesHold) P h
  have h0 := ten_lt_baseModulus h
  have hz1 : ‖P.modulusChange P.baseModulus l x‖ < 1 := by
    have := (hN.map_near_latticePoint P.baseModulus l h0 hl x 0 0).1; rw [latticePoint_zero_zero, sub_zero, latticePoint_zero_zero, sub_zero] at this
    exact this.1 hx
  have e := (latticeTransplant_eq_of_norm_sub_latticePoint_lt P.twists hl a (j := 0) (k := 0) (z := P.modulusChange P.baseModulus l x) (by rwa [latticePoint_zero_zero, sub_zero])).1
  rw [latticePoint_zero_zero, sub_zero, zero_add] at e
  show twistCoordOfLog l (latticeTransplant l (scaledBubbleTwist P.twists.radialTwist l a) (P.modulusChange P.baseModulus l x)) = _
  rw [e]
  have hζ : ‖localCoordAtOne (exp (P.modulusChange P.baseModulus l x))‖ < 3 / 2 := by
    have := ((Fact.out : TwoArtanhHalfProperties).norm_localCoord_exp_bounds _ hz1.le).2; linarith
  have hf : ‖scaledBubbleTwist P.twists.radialTwist l a (localCoordAtOne (exp (P.modulusChange P.baseModulus l x)))‖ < 2 := by
    have := norm_scaledBubbleTwist_le_max P.twists (l := l) (a := a) (localCoordAtOne (exp (P.modulusChange P.baseModulus l x))); have := exp_neg_two_mul_le_of_ten_lt hl
    have : max ‖localCoordAtOne (exp (P.modulusChange P.baseModulus l x))‖ (3 * Real.exp (-(2 * l))) < 2 := max_lt (by linarith) (by linarith)
    linarith
  simp only [twistCoordOfLog]
  rw [localCoordAtOne_exp_twoArtanhHalf hf, exp_mul_scaledBubbleTwist, ((((Fact.out : BubbleTwistProperties) P.twists).2.2 a _).2.2.2.2.2.2)]
  rfl

lemma twistedCoordinate_eq_modulusChange (P : LengthIndependentData) {l : ℝ} (_hl : 10 < l) (a : ℝ) (x : ℂ)
    (H : ‖latticeReduce l (P.modulusChange P.baseModulus l x)‖ < 1 → |logNorm (twistCoordOfLog l (latticeReduce l (P.modulusChange P.baseModulus l x)))| ≤ 1) :
    P.twistedCoordinate l a x = P.modulusChange P.baseModulus l x := by
  show latticeTransplant l (scaledBubbleTwist P.twists.radialTwist l a) (P.modulusChange P.baseModulus l x) = _
  unfold latticeTransplant; split_ifs with h1
  · rw [scaledBubbleTwist_eq_self_of_abs_logNorm_le_one P.twists (H (by linarith)), twoArtanhHalf_localCoordAtOne_exp (by linarith), latticeReduce]; ring
  · rfl

end
end MonopoleEquations.LatticeTransplantCoordinates
