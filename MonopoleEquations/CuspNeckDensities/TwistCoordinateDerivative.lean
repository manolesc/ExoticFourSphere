import MonopoleEquations.CuspNeckDensities.PeriodicCosecantProfileBounds
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityBounds
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

def bubbleCoordinate (l : ℝ) (W : ℂ) : ℂ := (Real.exp (2 * l) : ℂ) * localCoordAtOne (exp W)

lemma twistCoordOfLog_eq_twistCoordinate_bubbleCoordinate (l : ℝ) (W : ℂ) : twistCoordOfLog l W = twistCoordinate (bubbleCoordinate l W) := rfl

lemma exp_add_one_ne_zero_of_norm_lt_two (ha : TwoArtanhHalfProperties) {W : ℂ} (hW : ‖W‖ < 2) : exp W + 1 ≠ 0 := by
  intro h0
  have hE : exp W = -1 := by linear_combination h0
  have h1 := (ha.twoArtanhHalf_localCoord_exp W (by linarith)).1
  rw [hE] at h1
  have e1 : localCoordAtOne (-1) = 0 := by simp [localCoordAtOne]
  have e2 : twoArtanhHalf 0 = 0 := by simp [twoArtanhHalf]
  rw [e1, e2] at h1
  rw [← h1, Complex.exp_zero] at hE
  norm_num at hE

lemma puncturePos_pos_and_le_one {l : ℝ} (hp : LengthIndependentData.PunctureCoordSpec l) (hl : 0 ≤ l) : 0 < puncturePos l ∧ puncturePos l ≤ 1 := by
  have := hp.puncturePos_bounds
  have h1 : Real.exp (-(2 * l)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact ⟨lt_of_lt_of_le (by positivity) this.1, this.2.trans h1⟩

lemma bubbleCoordinate_ne_half_and_neg_half {l : ℝ} (ha : TwoArtanhHalfProperties) (hp : LengthIndependentData.PunctureCoordSpec l) (hl : 0 ≤ l) {W : ℂ} (hW : ‖W‖ < 2) :
    (W ≠ -(puncturePos l : ℂ) → 2 * bubbleCoordinate l W + 1 ≠ 0) ∧ (W ≠ (puncturePos l : ℂ) → 2 * bubbleCoordinate l W - 1 ≠ 0) := by
  obtain ⟨hp0, hp1⟩ := puncturePos_pos_and_le_one hp hl
  have hn : ‖((puncturePos l : ℝ) : ℂ)‖ < 3 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp0]; linarith
  have hn' : ‖-((puncturePos l : ℝ) : ℂ)‖ < 3 := by rwa [norm_neg]
  have hinv : ((Real.exp (-(2 * l)) : ℝ) : ℂ) = ((Real.exp (2 * l) : ℝ) : ℂ)⁻¹ := by
    rw [Real.exp_neg]; push_cast; rfl
  have he : ((Real.exp (2 * l) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  constructor
  · intro hne h0
    apply hne
    have : localCoordAtOne (exp W) = localCoordAtOne (exp (-(puncturePos l : ℂ))) := by
      rw [hp.localCoordAtOne_exp_puncturePos.2, Complex.ofReal_div, hinv]; simp only [Complex.ofReal_ofNat]
      unfold bubbleCoordinate at h0; field_simp; linear_combination h0
    rw [← (ha.twoArtanhHalf_localCoord_exp W (by linarith)).1, this, (ha.twoArtanhHalf_localCoord_exp _ hn').1]
  · intro hne h0
    apply hne
    have : localCoordAtOne (exp W) = localCoordAtOne (exp (puncturePos l : ℂ)) := by
      rw [hp.localCoordAtOne_exp_puncturePos.1, Complex.ofReal_div, hinv]; simp only [Complex.ofReal_ofNat]
      unfold bubbleCoordinate at h0; field_simp; linear_combination h0
    rw [← (ha.twoArtanhHalf_localCoord_exp W (by linarith)).1, this, (ha.twoArtanhHalf_localCoord_exp _ hn).1]

lemma hasDerivAt_localCoordAtOne_exp {W : ℂ} (hE : exp W + 1 ≠ 0) :
    HasDerivAt (fun y => localCoordAtOne (exp y)) (4 * exp W / (exp W + 1) ^ 2) W := by
  have h := (((Complex.hasDerivAt_exp W).sub_const 1).const_mul 2).fun_div
    ((Complex.hasDerivAt_exp W).add_const 1) hE
  have e : 4 * exp W / (exp W + 1) ^ 2 =
      (2 * exp W * (exp W + 1) - 2 * (exp W - 1) * exp W) / (exp W + 1) ^ 2 := by ring
  rw [e]; exact h

lemma hasDerivAt_twistCoordinate {η : ℂ} (h : 2 * η + 1 ≠ 0) : HasDerivAt twistCoordinate (4 / (2 * η + 1) ^ 2) η := by
  have := (((hasDerivAt_id' η).const_mul 2).sub_const 1).fun_div (((hasDerivAt_id' η).const_mul 2).add_const 1) h
  have e : 4 / (2 * η + 1) ^ 2 = (2 * 1 * (2 * η + 1) - (2 * η - 1) * (2 * 1)) / (2 * η + 1) ^ 2 := by
    ring
  rw [e]; exact this

lemma hasDerivAt_twistCoordOfLog (l : ℝ) {W : ℂ} (hE : exp W + 1 ≠ 0) (hη : 2 * bubbleCoordinate l W + 1 ≠ 0) :
    HasDerivAt (twistCoordOfLog l) (4 / (2 * bubbleCoordinate l W + 1) ^ 2 *
      ((Real.exp (2 * l) : ℂ) * (4 * exp W / (exp W + 1) ^ 2))) W :=
  (hasDerivAt_twistCoordinate hη).comp W ((hasDerivAt_localCoordAtOne_exp hE).const_mul _)

lemma deriv_twistCoordOfLog_div_eq (l : ℝ) {W : ℂ} (hE : exp W + 1 ≠ 0) (h1 : 2 * bubbleCoordinate l W + 1 ≠ 0) (h2 : 2 * bubbleCoordinate l W - 1 ≠ 0) :
    deriv (twistCoordOfLog l) W / twistCoordOfLog l W = 16 * (Real.exp (2 * l) : ℂ) * exp W /
      ((exp W + 1) ^ 2 * ((2 * bubbleCoordinate l W + 1) * (2 * bubbleCoordinate l W - 1))) := by
  rw [(hasDerivAt_twistCoordOfLog l hE h1).deriv, twistCoordOfLog_eq_twistCoordinate_bubbleCoordinate, twistCoordinate]
  field_simp
  ring

lemma triangularEndDepthSum_horizontalNeg_eq (c : ConstantChoice) (w : ℂ) : c.triangularEndDepthSum .horizontalNeg w = smoothRamp c.initialDepth (-2 * logNorm w) + smoothRamp c.initialDepth (2 * logNorm w) := by
  simp [ConstantChoice.triangularEndDepthSum, ConstantChoice.neighbourDepth, endDepth, isVertical, cornerInTriangle, Fin.sum_univ_three]

lemma triangularEndDepthSum_horizontalNeg_eq_of_norm_eq (c : ConstantChoice) {w w' : ℂ} (h : ‖w‖ = ‖w'‖) : c.triangularEndDepthSum .horizontalNeg w = c.triangularEndDepthSum .horizontalNeg w' := by
  rw [triangularEndDepthSum_horizontalNeg_eq, triangularEndDepthSum_horizontalNeg_eq, logNorm, logNorm, h]

end MonopoleEquations.CuspDensityBounds
