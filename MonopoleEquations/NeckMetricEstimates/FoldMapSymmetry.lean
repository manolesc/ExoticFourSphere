import MonopoleEquations.NeckMetricEstimates.NegConjReflection
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldReflection
open MonopoleEquations.BubbleGluing

theorem log_add_regularized_add_logSincProfile_eq_symm {A M a a' b : ℝ} (hA : 0 < A) (hM : 0 < M) (ha : 0 < a) (ha' : 0 < a')
    (hb : 0 ≤ b) (hs : a + a' = M - b) :
    -2 * Real.log ((A + (a - A)) / A) + regularizedLogSincProfile (M⁻¹ * (A + (a - A))) + logSincProfile (1 - M⁻¹ * (A + (a - A + b))) =
      2 * (Real.log A - Real.log M) + logSincProfile (a / M) + logSincProfile (a' / M) := by
  have e1 : A + (a - A) = a := by ring
  have e2 : 1 - M⁻¹ * (A + (a - A + b)) = a' / M := by field_simp; linarith
  rw [e1, e2, inv_mul_eq_div]
  have y0 : 0 < a / M := div_pos ha hM
  have y1 : a / M < 1 := by rw [div_lt_one hM]; linarith
  rw [logSincProfile_eq_neg_two_mul_log_add_regularized y0 y1, Real.log_div ha.ne' hA.ne', Real.log_div ha.ne' hM.ne']
  ring

theorem modelPotential_reflect_height {A M ah b : ℝ} (hA : 0 < A) (hM : 0 < M) (h1 : 0 < ah) (h2 : 0 < M - b - ah) (hb : 0 ≤ b) :
    modelPotential A M (ah - A) b = modelPotential A M ((M - b - ah) - A) b := by
  have k1 := log_add_regularized_add_logSincProfile_eq_symm (A := A) (M := M) (b := b) hA hM h1 h2 hb (by ring)
  have k2 := log_add_regularized_add_logSincProfile_eq_symm (A := A) (M := M) (b := b) hA hM h2 h1 hb (by ring)
  simp only [modelPotential, selfInteractionTerm, farInteractionTerm] at *
  linarith

theorem bounds_of_numericalHypotheses {K : BubblingData} (h : K.NumericalHypotheses) : 1 ≤ K.constants.lengthOffset ∧ 0 < K.kappa ∧ K.kappa ≤ 1 / 10 ^ 6 ∧ 1 ≤ K.gluing.depth ∧
    2 * K.gluing.depth ≤ K.fullWidth := by
  obtain ⟨hA, hk, hk1, hlarge₁, hlarge₂⟩ := h
  have hL : 1 ≤ K.gluing.depth := by
    by_contra hL
    push Not at hL
    have : √K.gluing.depth < 1 := by
      rcases le_or_gt K.gluing.depth 0 with h0 | h0
      · rw [Real.sqrt_eq_zero'.mpr h0]; norm_num
      · exact (Real.sqrt_lt_sqrt h0.le hL).trans_eq Real.sqrt_one
    have : K.kappa * √K.gluing.depth ≤ 1 / 10 ^ 6 * 1 :=
      mul_le_mul hk1 this.le (Real.sqrt_nonneg _) (by norm_num)
    linarith
  refine ⟨hA, hk, hk1, hL, ?_⟩
  simp only [BubblingData.fullWidth]; linarith

theorem foldZone_bounds_of_numericalHypotheses {K : BubblingData} (h : K.NumericalHypotheses) {M ah b : ℝ} (hM : K.fullWidth ≤ M) (hb0 : 0 ≤ b) (hb : b ≤ K.gluing.depth / 2)
    (h1 : 9 / 20 * M < ah + b / 2) (h2 : ah + b / 2 < 11 / 20 * M) :
    0 < M ∧ 13 / 40 * M < ah ∧ 13 / 40 * M < M - b - ah ∧ 2 * K.kappa * K.gluing.depth < 13 / 40 * M ∧
      1 ≤ ah / M / K.kappa - 1 ∧ 1 ≤ (M - b - ah) / M / K.kappa - 1 := by
  obtain ⟨hA, hk, hk1, hL, hML⟩ := bounds_of_numericalHypotheses h
  have hM0 : 0 < M := by linarith
  have hb' : b ≤ M / 4 := by linarith
  have a1 : 13 / 40 * M < ah := by linarith
  have a2 : 13 / 40 * M < M - b - ah := by linarith
  have hkL : 2 * K.kappa * K.gluing.depth < 13 / 40 * M := by nlinarith
  have q : ∀ t, 13 / 40 * M < t → 1 ≤ t / M / K.kappa - 1 := by
    intro t ht
    rw [le_sub_iff_add_le, le_div_iff₀ hk, le_div_iff₀ hM0]
    nlinarith
  exact ⟨hM0, a1, a2, hkL, q _ a1, q _ a2⟩

theorem interpolatedPotential_eq_modelPotential {K : BubblingData} (h : K.NumericalHypotheses) (p ah b : ℝ) (hah : 2 * K.kappa * K.gluing.depth ≤ ah) :
    K.interpolatedPotential p ah b = modelPotential K.constants.lengthOffset (K.widthOfDepth p b) (ah - K.constants.lengthOffset) b := by
  obtain ⟨hA, hk, hk1, hL, hML⟩ := bounds_of_numericalHypotheses h
  have : smoothStep (ah / (K.kappa * K.gluing.depth) - 1) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; linarith
  simp only [BubblingData.interpolatedPotential, this]; ring

theorem potentialPerturbation_reflect_height {K : BubblingData} (h : K.NumericalHypotheses) (p ah b : ℝ) (h1 : 2 * K.kappa * K.gluing.depth ≤ ah)
    (h2 : 2 * K.kappa * K.gluing.depth ≤ K.widthOfDepth p b - b - ah) (hM : 0 < K.widthOfDepth p b) (hb0 : 0 ≤ b) :
    K.potentialPerturbation p (K.widthOfDepth p b - b - ah, b) = K.potentialPerturbation p (ah, b) := by
  obtain ⟨hA, hk, hk1, hL, hML⟩ := bounds_of_numericalHypotheses h
  have hp : 0 < 2 * K.kappa * K.gluing.depth := by positivity
  simp only [BubblingData.potentialPerturbation]
  rw [interpolatedPotential_eq_modelPotential h p _ b h2, interpolatedPotential_eq_modelPotential h p _ b h1,
    modelPotential_reflect_height (by linarith) hM (by linarith) (by linarith : 0 < K.widthOfDepth p b - b - ah) hb0]

section
variable (K : BubblingData) (p : ℝ) (r : ℂ → ℂ)

theorem realFourSpaceToComplexPair_foldMap (y : RealFourSpace) :
    realFourSpaceToComplexPair (K.foldMap p r y) = (((-K.oppositeHeight p y : ℝ) : ℂ) + (y 1 : ℂ) * Complex.I, r (realFourSpaceToComplexPair y).2) := by
  simp only [BubblingData.foldMap, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem height_foldMap (y : RealFourSpace) : BubblingData.height (K.foldMap p r y) = K.oppositeHeight p y := by
  simp [BubblingData.height, BubblingData.foldMap, complexPairToRealFourSpace]

theorem baseDepth_foldMap (y : RealFourSpace) : K.baseDepth (K.foldMap p r y) = K.baseData.depth (r (realFourSpaceToComplexPair y).2) := by
  simp only [BubblingData.baseDepth, realFourSpaceToComplexPair_foldMap]

variable {K p r}
variable {y : RealFourSpace} (hb : K.baseData.depth (r (realFourSpaceToComplexPair y).2) = K.baseDepth y)
include hb

theorem widthAt_foldMap : K.widthAt p (K.foldMap p r y) = K.widthAt p y := by
  simp only [BubblingData.widthAt, baseDepth_foldMap, hb]

theorem shiftedHeight_foldMap : K.shiftedHeight (K.foldMap p r y) = K.widthAt p y - K.shiftedHeight y := by
  simp only [BubblingData.shiftedHeight, height_foldMap, baseDepth_foldMap, hb, BubblingData.oppositeHeight]; ring

theorem oppositeHeight_foldMap : K.oppositeHeight p (K.foldMap p r y) = BubblingData.height y := by
  simp only [BubblingData.oppositeHeight, widthAt_foldMap hb, baseDepth_foldMap, hb, height_foldMap]; ring

theorem widthCutoff_foldMap (hM : K.widthAt p y ≠ 0) : K.widthCutoff p (K.foldMap p r y) = 1 - K.widthCutoff p y := by
  simp only [BubblingData.widthCutoff, shiftedHeight_foldMap hb, widthAt_foldMap hb]
  rw [← smoothStep_one_sub]; congr 1; field_simp; ring

theorem neckCutoff_foldMap : K.neckCutoff p (K.foldMap p r y) = K.neckCutoff p y := by
  simp only [BubblingData.neckCutoff, baseDepth_foldMap, hb, height_foldMap, oppositeHeight_foldMap hb, widthAt_foldMap hb]; ring

theorem interpolationWeight_foldMap : K.interpolationWeight p (K.foldMap p r y) = K.interpolationWeight p y := by
  simp only [BubblingData.interpolationWeight, neckCutoff_foldMap hb]

theorem potential_foldMap (h : K.NumericalHypotheses) (σ : ℝ) (hU : (K.baseData.baseData σ).logDensity (r (realFourSpaceToComplexPair y).2) = (K.baseData.baseData σ).logDensity (realFourSpaceToComplexPair y).2)
    (h1 : 2 * K.kappa * K.gluing.depth ≤ BubblingData.height y) (h2 : 2 * K.kappa * K.gluing.depth ≤ K.oppositeHeight p y) (hM : 0 < K.widthAt p y)
    (hb0 : 0 ≤ K.baseDepth y) :
    K.potential p σ (K.foldMap p r y) = K.potential p σ y := by
  simp only [BubblingData.potential, realFourSpaceToComplexPair_foldMap, hU, height_foldMap, baseDepth_foldMap, hb]
  congr 1
  exact potentialPerturbation_reflect_height h p _ _ h1 h2 hM hb0

end

end MonopoleEquations.FoldReflection
