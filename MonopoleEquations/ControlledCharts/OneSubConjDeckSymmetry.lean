import MonopoleEquations.ControlledCharts.OneSubInvDeckSymmetry
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldingMapLogDeterminant
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma localCoordAtOne_one_sub (z : ℂ) : localCoordAtOne (1 - z) = -transitionAtZero z := by
  unfold localCoordAtOne transitionAtZero; rw [show 1 - z - 1 = -z by ring, show 1 - z + 1 = 2 - z by ring]; ring
lemma transitionAtInfinity_one_sub (z : ℂ) : transitionAtInfinity (1 - z) = -transitionAtInfinity z := by
  unfold transitionAtInfinity; rw [show 2 * (1 - z) - 1 = -(2 * z - 1) by ring, div_neg]
lemma transitionAtZero_one_sub (z : ℂ) : transitionAtZero (1 - z) = -localCoordAtOne z := by
  unfold localCoordAtOne transitionAtZero; rw [show 2 - (1 - z) = z + 1 by ring]; ring
lemma transitionAtZero_conj (w : ℂ) : transitionAtZero (conj w) = conj (transitionAtZero w) := by simp [transitionAtZero, map_div₀, map_ofNat]
lemma transitionAtInfinity_conj (w : ℂ) : transitionAtInfinity (conj w) = conj (transitionAtInfinity w) := by simp [transitionAtInfinity, map_div₀, map_ofNat]

theorem tubeModelPotential_verticalDeck_eq_pullback_folding [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] (hP : ProfileFunctionProperties) (hSI : FaceSymmetryProperties) {c : ConstantChoice} {g : GluingData}
    (hA : 0 < c.lengthOffset) (hL : 0 ≤ g.depth) (hs1 : 0 ≤ c.initialDepth) (hs3 : 0 ≤ c.terminalDepth) {p : ComplexTwoSpace} (hp1 : p.1 ≠ 0) (hp2 : p.2 ≠ 0)
    (hp3 : p.2 ≠ 1)
    (ha0 : 0 < c.lengthOffset + tubeLogWeight c.initialDepth .verticalDeck p) (ha1 : scaleParameter c g.depth * (c.lengthOffset + tubeLogWeight c.initialDepth .verticalDeck p) < 1)
    (hb0 : 0 < c.lengthOffset + (tubeLogWeight c.initialDepth .verticalDeck p + c.triangularEndDepthSum .verticalDeck p.2))
    (hb1 : scaleParameter c g.depth * (c.lengthOffset + (tubeLogWeight c.initialDepth .verticalDeck p + c.triangularEndDepthSum .verticalDeck p.2)) < 1) :
    c.tubeModelPotential (scaleParameter c g.depth) .verticalDeck p = volumeFormPullback (c.tubeModelPotential (scaleParameter c g.depth) .verticalDeck) g.normalizedVerticalFoldingMap p := by
  set Ψ : ComplexTwoSpace → ComplexTwoSpace := fun p => (-(g.expNegDepth : ℂ) / p.1, 1 - p.2) with hΨ
  have hW : g.normalizedVerticalFoldingMap = conjComplexPair ∘ Ψ := by funext p; simp [GluingData.normalizedVerticalFoldingMap, conjComplexPair, Ψ, map_div₀]
  have han : AnalyticAt ℂ Ψ p := (analyticAt_const.div analyticAt_fst hp1).prod (analyticAt_const.sub analyticAt_snd)
  have hJ : complexDerivDet Ψ p = (g.expNegDepth : ℂ) / p.1 ^ 2 * (-1) := by
    rw [complexDerivDet_eq_mul_sub_mul han.differentiableAt (by simp only [Ψ]; exact hasDerivAt_neg_div _ _ hp1)
      (by simp only [Ψ]; exact hasDerivAt_const _ _) (by simp only [Ψ]; exact hasDerivAt_const _ _)
      (by simp only [Ψ]; exact (hasDerivAt_id' _).const_sub _)]
    ring
  have hlj : logAbsDetFDeriv g.normalizedVerticalFoldingMap p = -2 * g.depth - 4 * logNorm p.1 := by
    rw [hW, logAbsDetFDeriv_conjComplexPair_comp han, hJ, mul_neg_one, logNorm_neg, logNorm_div (expNegDepth_ne_zero g) (pow_ne_zero 2 hp1), logNorm_sq, logNorm_expNegDepth]; ring
  set w := p.2 with hwdef
  set z := conj w with hzdef
  set w' := 1 - z with hw'def
  have hz0 : z ≠ 0 := by simpa [hzdef] using hp2
  have hz1 : z ≠ 1 := by
    intro h; apply hp3; have := congrArg conj h; simpa [hzdef] using this
  have hW2 : (g.normalizedVerticalFoldingMap p).2 = w' := rfl
  have hW1' : (g.normalizedVerticalFoldingMap p).1 = -(g.expNegDepth : ℂ) / conj p.1 := rfl
  have huPw' : pantsLogDensity w' = pantsLogDensity w := by
    rw [hw'def, (hSI.planePotential_invariant_strictSubharmonic z hz0 hz1).2.2.1, hzdef, (hSI.planePotential_invariant_strictSubharmonic w hp2 hp3).2.1]
  have r0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
  have r1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
  have r2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
  have hbd : ∀ j, endDepth .verticalDeck (Equiv.swap 0 2 j) w' = endDepth .verticalDeck j w := by
    intro j; obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · rw [r0]; simp [endDepth, isVertical, hw'def, localCoordAtOne_one_sub, logNorm_neg, hzdef, transitionAtZero_conj, logNorm_conj]
    · rw [r1]; simp [endDepth, isVertical, hw'def, transitionAtInfinity_one_sub, logNorm_neg, hzdef, transitionAtInfinity_conj, logNorm_conj]
    · rw [r2]; simp [endDepth, isVertical, hw'def, transitionAtZero_one_sub, logNorm_neg, hzdef, localCoordAtOne_conj, logNorm_conj]
  have hlb : ∀ j, c.neighbourDepth .verticalDeck (Equiv.swap 0 2 j) w' = c.neighbourDepth .verticalDeck j w := fun j => by simp only [ConstantChoice.neighbourDepth, hbd]
  have htri : ∀ j, cornerInTriangle .verticalDeck (Equiv.swap 0 2 j) = cornerInTriangle .verticalDeck j := by
    intro j; obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · rw [r0]; rfl
    · rw [r1]
    · rw [r2]; rfl
  have hrP : ∀ j, c.terminalDepth < c.neighbourDepth .verticalDeck j w → pantsEndLogDensity .verticalDeck (Equiv.swap 0 2 j) w' = pantsEndLogDensity .verticalDeck j w := by
    intro j hj
    have hb := endDepth_pos_of_lt_neighbourDepth hs1 hs3 hj
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · rw [r0]
      have hv : transitionAtZero w ≠ 0 := by apply ne_zero_of_logNorm_ne_zero; simp [endDepth, isVertical] at hb; linarith
      obtain ⟨h1, h2⟩ := ne_zero_of_transitionAtZero_ne_zero hv
      have hX' : localCoordAtOne w' ≠ 0 := by
        rw [hw'def, localCoordAtOne_one_sub, hzdef, transitionAtZero_conj]; simpa using hv
      obtain ⟨a1, a2⟩ := ne_zero_of_localCoordAtOne_ne_zero hX'
      rw [pantsEndLogDensity_two .verticalDeck a1 a2, pantsEndLogDensity_zero_of_isVertical (D := .verticalDeck) rfl h1 h2, huPw']
      have e : 2 / ((w' + 1) * (w' - 1)) = -conj (2 / (w * (2 - w))) := by
        rw [show (w' + 1) * (w' - 1) = -(z * (2 - z)) by rw [hw'def]; ring, div_neg]
        simp [hzdef, map_div₀, map_ofNat]
      rw [e, logNorm_neg, logNorm_conj]
    · rw [r1]
      have hv : transitionAtInfinity w ≠ 0 := by apply ne_zero_of_logNorm_ne_zero; simp [endDepth, isVertical] at hb; linarith
      have h1 := ne_zero_of_transitionAtInfinity_ne_zero hv
      have h1' := ne_zero_of_transitionAtInfinity_ne_zero (show transitionAtInfinity w' ≠ 0 by rw [hw'def, transitionAtInfinity_one_sub, hzdef, transitionAtInfinity_conj]; simpa using hv)
      rw [pantsEndLogDensity_one_of_isVertical (D := .verticalDeck) rfl h1', pantsEndLogDensity_one_of_isVertical (D := .verticalDeck) rfl h1, huPw']
      have e : -2 / (2 * w' - 1) = -conj (-2 / (2 * w - 1)) := by
        rw [show 2 * w' - 1 = -(2 * z - 1) by rw [hw'def]; ring, div_neg]
        simp [hzdef, map_div₀, map_ofNat]
      rw [e, logNorm_neg, logNorm_conj]
    · rw [r2]
      have hX : localCoordAtOne w ≠ 0 := by apply ne_zero_of_logNorm_ne_zero; simp [endDepth, isVertical] at hb; linarith
      obtain ⟨a1, a2⟩ := ne_zero_of_localCoordAtOne_ne_zero hX
      have hv' : transitionAtZero w' ≠ 0 := by rw [hw'def, transitionAtZero_one_sub, hzdef, localCoordAtOne_conj]; simpa using hX
      obtain ⟨b1, b2⟩ := ne_zero_of_transitionAtZero_ne_zero hv'
      rw [pantsEndLogDensity_zero_of_isVertical (D := .verticalDeck) rfl b1 b2, pantsEndLogDensity_two .verticalDeck a1 a2, huPw']
      have e : 2 / (w' * (2 - w')) = -conj (2 / ((w + 1) * (w - 1))) := by
        rw [show w' * (2 - w') = -((z + 1) * (z - 1)) by rw [hw'def]; ring, div_neg]
        simp [hzdef, map_div₀, map_ofNat]
      rw [e, logNorm_neg, logNorm_conj]
  obtain ⟨hltp, huB⟩ := triangularEndDepthSum_basePotential_perm (scaleParameter c g.depth) .verticalDeck .verticalDeck (Equiv.swap 0 2) w w' hs3 hlb htri hrP
  have hgam : ∀ w, rampedDepthCorrection c.initialDepth .verticalDeck w = -(c.neighbourDepth .verticalDeck 2 w) / 2 := fun w => by simp [rampedDepthCorrection, isVertical, ConstantChoice.neighbourDepth]
  have hraw : ∀ p : ComplexTwoSpace, tubeLogWeight c.initialDepth .verticalDeck p = 2 * (-logNorm p.1 - c.neighbourDepth .verticalDeck 2 p.2 / 2) :=
    fun p => by simp [tubeLogWeight, faceMultiplicity, isVertical, hgam]; ring
  have hlt : c.triangularEndDepthSum .verticalDeck w = c.neighbourDepth .verticalDeck 0 w + c.neighbourDepth .verticalDeck 2 w := by simp [ConstantChoice.triangularEndDepthSum, cornerInTriangle, Fin.sum_univ_three]
  have lgW : logNorm (g.normalizedVerticalFoldingMap p).1 = -g.depth - logNorm p.1 := by
    rw [hW1', logNorm_div (neg_ne_zero.2 (expNegDepth_ne_zero g)) (by simpa using hp1), logNorm_neg, logNorm_expNegDepth, logNorm_conj]
  have hR1 : tubeLogWeight c.initialDepth .verticalDeck (g.normalizedVerticalFoldingMap p) = 2 * g.depth - (tubeLogWeight c.initialDepth .verticalDeck p + c.triangularEndDepthSum .verticalDeck w) := by
    rw [hraw, hraw, hW2, lgW, hlt]
    have := hlb 0; rw [r0] at this; rw [this]; ring
  have hs := selfInteractionTerm_add_farInteractionTerm_symm hP hA hL ha0 ha1 hb0 hb1
  simp only [ConstantChoice.tubeModelPotential, volumeFormPullback]
  rw [hR1, hW2, hltp]
  have e : 2 * g.depth - (tubeLogWeight c.initialDepth .verticalDeck p + c.triangularEndDepthSum .verticalDeck w) + c.triangularEndDepthSum .verticalDeck w = 2 * g.depth - tubeLogWeight c.initialDepth .verticalDeck p := by ring
  rw [e, hlj, lgW]
  simp only [scaleParameter] at *
  linarith [hs, huB, huPw']

end MonopoleEquations.FoldingMapLogDeterminant
