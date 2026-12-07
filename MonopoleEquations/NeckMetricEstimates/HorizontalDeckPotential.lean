import MonopoleEquations.NeckMetricEstimates.PotentialFrameSmoothness
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.PotentialFrameSmoothness
open BubbleGluing

theorem complexPairToRealFourSpace_apply_zero (z : ℂ × ℂ) : complexPairToRealFourSpace z 0 = z.1.re := rfl

theorem widthOfDepth_zero (K : BubblingData) (b : ℝ) : K.widthOfDepth 0 b = K.fullWidth := by
  simp [BubblingData.widthOfDepth, BubblingData.widthExponent, Real.smoothTransition.zero_of_nonpos (le_refl (0 : ℝ))]

theorem potentialPerturbation_zero_eq (K : BubblingData) (a b : ℝ) : K.potentialPerturbation 0 (a, b) =
    selfInteractionTerm K.constants.lengthOffset K.fullWidth⁻¹ (a - K.constants.lengthOffset) + farInteractionTerm K.constants.lengthOffset K.fullWidth⁻¹ (a - K.constants.lengthOffset + b) := by
  simp only [BubblingData.potentialPerturbation, BubblingData.interpolatedPotential, widthOfDepth_zero, modelPotential]; ring

theorem potentialPerturbation_eq_potentialPerturbation_zero (K : BubblingData) (p a b : ℝ) (h : smoothStep (a / (K.kappa * K.gluing.depth) - 1) = 0 ∨ K.widthOfDepth p b = K.fullWidth) :
    K.potentialPerturbation p (a, b) = K.potentialPerturbation 0 (a, b) := by
  rcases h with h | h
  · simp only [BubblingData.potentialPerturbation, BubblingData.interpolatedPotential, h, widthOfDepth_zero]; ring
  · simp only [BubblingData.potentialPerturbation, BubblingData.interpolatedPotential, h, widthOfDepth_zero]

theorem tubeModelPotential_eq (K : BubblingData) (D : TubeFace) (q : ComplexTwoSpace) : K.constants.tubeModelPotential (scaleParameter K.constants K.gluing.depth) D q =
    -2 * logNorm q.1 + K.constants.basePotential (scaleParameter K.constants K.gluing.depth) D q.2 + K.potentialPerturbation 0 (K.constants.lengthOffset + tubeLogWeight K.constants.initialDepth D q, K.constants.triangularEndDepthSum D q.2) := by
  rw [potentialPerturbation_zero_eq]
  simp only [ConstantChoice.tubeModelPotential, add_sub_cancel_left]
  rw [← add_assoc]; rfl

theorem tubeLogWeight_horizontalDeck (a : ℝ) (q : ComplexTwoSpace) : tubeLogWeight a .horizontalDeck q = -logNorm q.1 + rampedDepthCorrection a .horizontalDeck q.2 := by
  simp [tubeLogWeight, faceMultiplicity, isVertical]

theorem triangularEndDepthSum_horizontalDeck (c : ConstantChoice) (w : ℂ) : c.triangularEndDepthSum .horizontalDeck w = 0 := by
  simp [ConstantChoice.triangularEndDepthSum, cornerInTriangle, Fin.sum_univ_three]

theorem interpolationWeight_eq_one (K : BubblingData) (p : ℝ) (x : RealFourSpace) (hN : K.NumericalHypotheses) (hL : 0 < K.gluing.depth) (hah : BubblingData.height x < K.kappa * K.gluing.depth)
    (hM : K.fullWidth ≤ K.widthAt p x) : K.interpolationWeight p x = 1 := by
  have hκ : 0 < K.kappa := hN.2.1
  have hML : K.gluing.depth ≤ K.fullWidth := by unfold BubblingData.fullWidth; linarith [hN.1]
  have hMM : 0 < K.widthAt p x := by linarith
  have h0 : smoothStep (BubblingData.height x / K.widthAt p x / K.kappa - 1) = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    rw [div_div, sub_nonpos, div_le_one (by positivity)]
    nlinarith
  simp [BubblingData.interpolationWeight, BubblingData.neckCutoff, h0]

theorem re_eq_of_exp_eq_real_exp_mul {s t : ℂ} {g : ℝ} {w : ℂ} (ht : t.re = 0)
    (h : Complex.exp s = (Real.exp g : ℂ) * Complex.exp t * (unitVector w)⁻¹) : s.re = g := by
  have hw : w ≠ 0 := by
    rintro rfl
    have : Complex.exp s = 0 := by simp [h, unitVector]
    exact Complex.exp_ne_zero s this
  have hu : ‖unitVector w‖ = 1 := by
    simp [unitVector, hw]
  have := congrArg norm h
  rw [Complex.norm_exp, norm_mul, norm_mul, norm_inv, hu, Complex.norm_exp, ht] at this
  simp at this
  exact this

theorem complexDerivDet_exp_prod (a : ℂ) (q : ℂ × ℂ) :
    complexDerivDet (fun w : ℂ × ℂ => (Complex.exp (a + w.1), w.2)) q = Complex.exp (a + q.1) := by
  have hd : HasFDerivAt (fun w : ℂ × ℂ => (Complex.exp (a + w.1), w.2))
      ((Complex.exp (a + q.1) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)) q :=
    ((hasFDerivAt_fst.const_add a).cexp).prodMk hasFDerivAt_snd
  simp [complexDerivDet, hd.fderiv]

theorem analyticAt_exp_prod (a : ℂ) (q : ℂ × ℂ) : AnalyticAt ℂ (fun w : ℂ × ℂ => (Complex.exp (a + w.1), w.2)) q :=
  ((analyticAt_const.add analyticAt_fst).cexp).prod analyticAt_snd

end MonopoleEquations.PotentialFrameSmoothness
