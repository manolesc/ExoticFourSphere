import MonopoleEquations.ControlledCharts.HorizontalGluingPullback
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldingMapLogDeterminant
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma transitionAtZero_one_sub_inv {w : ℂ} (hw : w ≠ 0) : transitionAtZero (1 - w⁻¹) = localCoordAtOne w := by
  unfold transitionAtZero localCoordAtOne
  rw [show 2 * (1 - w⁻¹) = 2 * (w - 1) / w by field_simp, show 2 - (1 - w⁻¹) = (w + 1) / w by field_simp; ring,
    div_div_div_cancel_right₀ hw]

lemma transitionAtInfinity_one_sub_inv {w : ℂ} (hw : w ≠ 0) : transitionAtInfinity (1 - w⁻¹) = -transitionAtZero w := by
  unfold transitionAtZero transitionAtInfinity
  rw [show 2 * (1 - w⁻¹) - 1 = (w - 2) / w by field_simp; ring, div_div_eq_mul_div,
    show w - 2 = -(2 - w) by ring, div_neg]

lemma localCoordAtOne_one_sub_inv {w : ℂ} (hw : w ≠ 0) : localCoordAtOne (1 - w⁻¹) = -transitionAtInfinity w := by
  unfold localCoordAtOne transitionAtInfinity
  rw [show 2 * (1 - w⁻¹ - 1) = -2 / w by field_simp; ring, show 1 - w⁻¹ + 1 = (2 * w - 1) / w by field_simp; ring,
    div_div_div_cancel_right₀ hw, neg_div]

lemma hasDerivAt_one_sub_inv (z : ℂ) (hz : z ≠ 0) : HasDerivAt (fun t : ℂ => 1 - t⁻¹) (z ^ 2)⁻¹ z := by
  have := (hasDerivAt_inv hz).const_sub (1 : ℂ)
  exact this.congr_deriv (by ring)

theorem isHolomorphicWithSignAt_and_tubeModelPotential_verticalInvDeck_eq [Fact LogAbsDetFDerivPullbackProperties] (hP : ProfileFunctionProperties) (hSI : FaceSymmetryProperties) {c : ConstantChoice} {g : GluingData}
    (hA : 0 < c.lengthOffset) (hL : 0 ≤ g.depth) (hs1 : 0 ≤ c.initialDepth) (hs3 : 0 ≤ c.terminalDepth) {p : ComplexTwoSpace} (hp1 : p.1 ≠ 0) (hp2 : p.2 ≠ 0)
    (hp3 : p.2 ≠ 1)
    (ha0 : 0 < c.lengthOffset + tubeLogWeight c.initialDepth .verticalInvDeck p) (ha1 : scaleParameter c g.depth * (c.lengthOffset + tubeLogWeight c.initialDepth .verticalInvDeck p) < 1)
    (hb0 : 0 < c.lengthOffset + (tubeLogWeight c.initialDepth .verticalInvDeck p + c.triangularEndDepthSum .verticalInvDeck p.2))
    (hb1 : scaleParameter c g.depth * (c.lengthOffset + (tubeLogWeight c.initialDepth .verticalInvDeck p + c.triangularEndDepthSum .verticalInvDeck p.2)) < 1) :
    IsHolomorphicWithSignAt g.normalizedVerticalGluingMap 1 p ∧ c.tubeModelPotential (scaleParameter c g.depth) .verticalInvDeck p = volumeFormPullback (c.tubeModelPotential (scaleParameter c g.depth) .vertical) g.normalizedVerticalGluingMap p := by
  have han : AnalyticAt ℂ g.normalizedVerticalGluingMap p :=
    (analyticAt_const.div analyticAt_fst hp1).prod (analyticAt_const.sub (analyticAt_snd.inv hp2))
  have hJ : complexDerivDet g.normalizedVerticalGluingMap p = (g.expNegDepth : ℂ) / p.1 ^ 2 * (p.2 ^ 2)⁻¹ := by
    rw [complexDerivDet_eq_mul_sub_mul han.differentiableAt (by simp only [GluingData.normalizedVerticalGluingMap]; exact hasDerivAt_neg_div _ _ hp1)
      (by simp only [GluingData.normalizedVerticalGluingMap]; exact hasDerivAt_const _ _) (by simp only [GluingData.normalizedVerticalGluingMap]; exact hasDerivAt_const _ _)
      (by simp only [GluingData.normalizedVerticalGluingMap]; exact hasDerivAt_one_sub_inv _ hp2)]
    ring
  have hJ0 : complexDerivDet g.normalizedVerticalGluingMap p ≠ 0 := by
    rw [hJ]; exact mul_ne_zero (div_ne_zero (expNegDepth_ne_zero g) (pow_ne_zero 2 hp1)) (inv_ne_zero (pow_ne_zero 2 hp2))
  have hhol : IsHolomorphicWithSignAt g.normalizedVerticalGluingMap 1 p := Or.inl ⟨rfl, han, hJ0⟩
  refine ⟨hhol, ?_⟩
  have hlj : logAbsDetFDeriv g.normalizedVerticalGluingMap p = -2 * g.depth - 4 * logNorm p.1 - 4 * logNorm p.2 := by
    rw [logAbsDetFDeriv_eq_of_isHolomorphicWithSignAt hhol, hJ, logNorm_mul (div_ne_zero (expNegDepth_ne_zero g) (pow_ne_zero 2 hp1)) (inv_ne_zero (pow_ne_zero 2 hp2)),
      logNorm_div (expNegDepth_ne_zero g) (pow_ne_zero 2 hp1), logNorm_inv, logNorm_sq, logNorm_sq, logNorm_expNegDepth]; ring
  set w := p.2 with hwdef
  set w' := 1 - w⁻¹ with hw'def
  have hW2' : (g.normalizedVerticalGluingMap p).2 = w' := rfl
  have hW1' : (g.normalizedVerticalGluingMap p).1 = -(g.expNegDepth : ℂ) / p.1 := rfl
  have hwi : w⁻¹ ≠ 0 := inv_ne_zero hp2
  have hwi1 : w⁻¹ ≠ 1 := by intro h; apply hp3; rw [← inv_inv w, h, inv_one]
  have huPw' : pantsLogDensity w' = pantsLogDensity w + 4 * logNorm w := by
    have h1 := (hSI.planePotential_invariant_strictSubharmonic w⁻¹ hwi hwi1).2.2.1
    have h2 := (hSI.planePotential_invariant_strictSubharmonic w hp2 hp3).2.2.2.1
    rw [hw'def, h1]; linarith
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  have hbd : ∀ j, endDepth .vertical (finRotate 3 j) w' = endDepth .verticalInvDeck j w := by
    intro j; obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · rw [r0]; simp [endDepth, isVertical, hw'def, transitionAtInfinity_one_sub_inv hp2, logNorm_neg]
    · rw [r1]; simp [endDepth, isVertical, hw'def, localCoordAtOne_one_sub_inv hp2, logNorm_neg]
    · rw [r2]; simp [endDepth, isVertical, hw'def, transitionAtZero_one_sub_inv hp2]
  have hlb : ∀ j, c.neighbourDepth .vertical (finRotate 3 j) w' = c.neighbourDepth .verticalInvDeck j w := fun j => by simp only [ConstantChoice.neighbourDepth, hbd]
  have htri : ∀ j, cornerInTriangle .vertical (finRotate 3 j) = cornerInTriangle .verticalInvDeck j := by
    intro j; obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · rw [r0]; rfl
    · rw [r1]; rfl
    · rw [r2]; rfl
  have hrP : ∀ j, c.terminalDepth < c.neighbourDepth .verticalInvDeck j w → pantsEndLogDensity .vertical (finRotate 3 j) w' = pantsEndLogDensity .verticalInvDeck j w := by
    intro j hj
    have hb := endDepth_pos_of_lt_neighbourDepth hs1 hs3 hj
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · rw [r0]
      have hv : transitionAtZero w ≠ 0 := by apply ne_zero_of_logNorm_ne_zero; simp [endDepth, isVertical] at hb; linarith
      obtain ⟨-, h2⟩ := ne_zero_of_transitionAtZero_ne_zero hv
      have h2' := ne_zero_of_transitionAtInfinity_ne_zero (show transitionAtInfinity w' ≠ 0 by rw [hw'def, transitionAtInfinity_one_sub_inv hp2]; exact neg_ne_zero.2 hv)
      rw [pantsEndLogDensity_one_of_isVertical (D := .vertical) rfl h2', pantsEndLogDensity_zero_of_isVertical (D := .verticalInvDeck) rfl hp2 h2, huPw']
      have h3 : w - 2 ≠ 0 := fun h => h2 (by linear_combination -h)
      have e : -2 / (2 * w' - 1) = w ^ 2 * (2 / (w * (2 - w))) := by
        rw [show 2 * w' - 1 = (w - 2) / w by rw [hw'def]; field_simp <;> ring, div_div_eq_mul_div]
        field_simp <;> ring
      rw [e, logNorm_mul (pow_ne_zero 2 hp2) (div_ne_zero two_ne_zero (mul_ne_zero hp2 h2)), logNorm_sq]; ring
    · rw [r1]
      have hv : transitionAtInfinity w ≠ 0 := by apply ne_zero_of_logNorm_ne_zero; simp [endDepth, isVertical] at hb; linarith
      have h1 := ne_zero_of_transitionAtInfinity_ne_zero hv
      have hX' : localCoordAtOne w' ≠ 0 := by rw [hw'def, localCoordAtOne_one_sub_inv hp2]; exact neg_ne_zero.2 hv
      obtain ⟨a1, a2⟩ := ne_zero_of_localCoordAtOne_ne_zero hX'
      rw [pantsEndLogDensity_two .vertical a1 a2, pantsEndLogDensity_one_of_isVertical (D := .verticalInvDeck) rfl h1, huPw']
      have e : 2 / ((w' + 1) * (w' - 1)) = w ^ 2 * (-2 / (2 * w - 1)) := by
        rw [show (w' + 1) * (w' - 1) = -(2 * w - 1) / w ^ 2 by rw [hw'def]; field_simp <;> ring]
        field_simp <;> ring
      rw [e, logNorm_mul (pow_ne_zero 2 hp2) (div_ne_zero (neg_ne_zero.2 two_ne_zero) h1), logNorm_sq]; ring
    · rw [r2]
      have hX : localCoordAtOne w ≠ 0 := by apply ne_zero_of_logNorm_ne_zero; simp [endDepth, isVertical] at hb; linarith
      obtain ⟨a1, a2⟩ := ne_zero_of_localCoordAtOne_ne_zero hX
      have hv' : transitionAtZero w' ≠ 0 := by rw [hw'def, transitionAtZero_one_sub_inv hp2]; exact hX
      obtain ⟨b1, b2⟩ := ne_zero_of_transitionAtZero_ne_zero hv'
      rw [pantsEndLogDensity_zero_of_isVertical (D := .vertical) rfl b1 b2, pantsEndLogDensity_two .verticalInvDeck a1 a2, huPw']
      have e : 2 / (w' * (2 - w')) = w ^ 2 * (2 / ((w + 1) * (w - 1))) := by
        rw [show w' * (2 - w') = (w + 1) * (w - 1) / w ^ 2 by rw [hw'def]; field_simp <;> ring]
        field_simp <;> ring
      rw [e, logNorm_mul (pow_ne_zero 2 hp2) (div_ne_zero two_ne_zero (mul_ne_zero a1 a2)), logNorm_sq]; ring
  obtain ⟨hltp, huB⟩ := triangularEndDepthSum_basePotential_perm (scaleParameter c g.depth) .verticalInvDeck .vertical (finRotate 3) w w' hs3 hlb htri hrP
  have hgam : ∀ D, isVertical D = true → ∀ w, rampedDepthCorrection c.initialDepth D w = -(c.neighbourDepth D 2 w) / 2 := fun D hD w => by
    simp [rampedDepthCorrection, hD, ConstantChoice.neighbourDepth]
  have hraw : ∀ D, isVertical D = true → ∀ p : ComplexTwoSpace, tubeLogWeight c.initialDepth D p = 2 * (-logNorm p.1 - c.neighbourDepth D 2 p.2 / 2) :=
    fun D hD p => by simp [tubeLogWeight, faceMultiplicity, hD, hgam D hD]; ring
  have hlt : c.triangularEndDepthSum .verticalInvDeck w = c.neighbourDepth .verticalInvDeck 1 w + c.neighbourDepth .verticalInvDeck 2 w := by simp [ConstantChoice.triangularEndDepthSum, cornerInTriangle, Fin.sum_univ_three]
  have lgW : logNorm (g.normalizedVerticalGluingMap p).1 = -g.depth - logNorm p.1 := by
    rw [hW1', logNorm_div (neg_ne_zero.2 (expNegDepth_ne_zero g)) hp1, logNorm_neg, logNorm_expNegDepth]
  have hR1 : tubeLogWeight c.initialDepth .vertical (g.normalizedVerticalGluingMap p) = 2 * g.depth - (tubeLogWeight c.initialDepth .verticalInvDeck p + c.triangularEndDepthSum .verticalInvDeck w) := by
    rw [hraw .vertical rfl, hraw .verticalInvDeck rfl, hW2', lgW, hlt]
    have := hlb 1; rw [r1] at this; rw [this]; ring
  have hs := selfInteractionTerm_add_farInteractionTerm_symm hP hA hL ha0 ha1 hb0 hb1
  simp only [ConstantChoice.tubeModelPotential, volumeFormPullback]
  rw [hR1, hW2', hltp]
  have e : 2 * g.depth - (tubeLogWeight c.initialDepth .verticalInvDeck p + c.triangularEndDepthSum .verticalInvDeck w) + c.triangularEndDepthSum .verticalInvDeck w = 2 * g.depth - tubeLogWeight c.initialDepth .verticalInvDeck p := by ring
  rw [e, hlj, lgW]
  simp only [scaleParameter] at *
  linarith [hs, huB, huPw']

end MonopoleEquations.FoldingMapLogDeterminant
