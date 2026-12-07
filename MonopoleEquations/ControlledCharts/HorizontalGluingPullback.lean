import MonopoleEquations.ControlledCharts.LogNormIdentities
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldingMapLogDeterminant
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma ne_zero_of_transitionAtZero_ne_zero {w : ℂ} (h : transitionAtZero w ≠ 0) : w ≠ 0 ∧ 2 - w ≠ 0 := by
  unfold transitionAtZero at h; constructor <;> intro h' <;> simp [h'] at h
lemma ne_zero_of_transitionAtInfinity_ne_zero {w : ℂ} (h : transitionAtInfinity w ≠ 0) : 2 * w - 1 ≠ 0 := by
  unfold transitionAtInfinity at h; intro h'; simp [h'] at h
lemma ne_zero_of_localCoordAtOne_ne_zero {w : ℂ} (h : localCoordAtOne w ≠ 0) : w + 1 ≠ 0 ∧ w - 1 ≠ 0 := by
  unfold localCoordAtOne at h; constructor <;> intro h' <;> simp [h'] at h
lemma localCoordAtOne_conj (w : ℂ) : localCoordAtOne (conj w) = conj (localCoordAtOne w) := by simp [localCoordAtOne, map_div₀, map_ofNat]

lemma endDepth_pos_of_lt_neighbourDepth {c : ConstantChoice} {D : TubeFace} {j : Fin 3} {w : ℂ} (hs1 : 0 ≤ c.initialDepth) (hs3 : 0 ≤ c.terminalDepth)
    (h : c.terminalDepth < c.neighbourDepth D j w) : 0 < endDepth D j w := by
  have := lt_of_smoothRamp_pos (lt_of_le_of_lt hs3 h : 0 < smoothRamp c.initialDepth (endDepth D j w)); linarith

lemma expNegDepth_ne_zero (g : GluingData) : (g.expNegDepth : ℂ) ≠ 0 := by simp [GluingData.expNegDepth]
lemma logNorm_expNegDepth (g : GluingData) : logNorm (g.expNegDepth : ℂ) = -g.depth := by simp only [GluingData.expNegDepth, logNorm_ofReal_exp]

lemma hasDerivAt_neg_div (a z : ℂ) (hz : z ≠ 0) : HasDerivAt (fun t : ℂ => -a / t) (a / z ^ 2) z := by
  have := (hasDerivAt_inv hz).const_mul (-a)
  refine (this.congr_deriv (by field_simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp [div_eq_mul_inv]

theorem tubeModelPotential_horizontal_eq_pullback_gluing [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] (hP : ProfileFunctionProperties) (hSI : FaceSymmetryProperties) {c : ConstantChoice} {g : GluingData}
    (hA : 0 < c.lengthOffset) (hL : 0 ≤ g.depth) (hs1 : 0 ≤ c.initialDepth) (hs3 : 0 ≤ c.terminalDepth) {p : ComplexTwoSpace} (hp1 : p.1 ≠ 0) (hp2 : p.2 ≠ 0)
    (hp3 : p.2 ≠ 1)
    (ha0 : 0 < c.lengthOffset + tubeLogWeight c.initialDepth .horizontal p) (ha1 : scaleParameter c g.depth * (c.lengthOffset + tubeLogWeight c.initialDepth .horizontal p) < 1)
    (hb0 : 0 < c.lengthOffset + (tubeLogWeight c.initialDepth .horizontal p + c.triangularEndDepthSum .horizontal p.2))
    (hb1 : scaleParameter c g.depth * (c.lengthOffset + (tubeLogWeight c.initialDepth .horizontal p + c.triangularEndDepthSum .horizontal p.2)) < 1) :
    c.tubeModelPotential (scaleParameter c g.depth) .horizontal p = volumeFormPullback (c.tubeModelPotential (scaleParameter c g.depth) .horizontal) g.normalizedHorizontalGluingMap p := by
  set Ψ : ComplexTwoSpace → ComplexTwoSpace := fun p => (-(g.expNegDepth : ℂ) ^ 2 / p.1, p.2) with hΨ
  have hW : g.normalizedHorizontalGluingMap = conjComplexPair ∘ Ψ := by funext p; simp [GluingData.normalizedHorizontalGluingMap, conjComplexPair, Ψ, map_div₀]
  have han : AnalyticAt ℂ Ψ p := by
    exact (analyticAt_const.div analyticAt_fst hp1).prod analyticAt_snd
  have hJ : complexDerivDet Ψ p = (g.expNegDepth : ℂ) ^ 2 / p.1 ^ 2 := by
    rw [complexDerivDet_eq_mul_sub_mul han.differentiableAt (by simp only [Ψ]; exact hasDerivAt_neg_div _ _ hp1)
      (by simp only [Ψ]; exact hasDerivAt_const _ _) (by simp only [Ψ]; exact hasDerivAt_const _ _)
      (by simp only [Ψ]; exact hasDerivAt_id _)]
    ring
  have hlj : logAbsDetFDeriv g.normalizedHorizontalGluingMap p = -4 * g.depth - 4 * logNorm p.1 := by
    rw [hW, logAbsDetFDeriv_conjComplexPair_comp han, hJ, logNorm_div (pow_ne_zero 2 (expNegDepth_ne_zero g)) (pow_ne_zero 2 hp1), logNorm_sq, logNorm_sq, logNorm_expNegDepth]; ring
  set w := p.2 with hwdef
  have hw1' : conj w ≠ 0 := by simpa using hp2
  have hw2' : conj w ≠ 1 := by
    intro h; apply hp3; have := congrArg conj h; simpa using this
  have hW2 : (g.normalizedHorizontalGluingMap p).2 = conj w := rfl
  have hW1' : (g.normalizedHorizontalGluingMap p).1 = -(g.expNegDepth : ℂ) ^ 2 / conj p.1 := rfl
  have hbd : ∀ j, endDepth .horizontal j (conj w) = endDepth .horizontal j w := by
    intro j; fin_cases j <;> simp [endDepth, isVertical, logNorm_conj, localCoordAtOne_conj]
  have hlb : ∀ j, c.neighbourDepth .horizontal (Equiv.refl (Fin 3) j) (conj w) = c.neighbourDepth .horizontal j w := fun j => by
    simp [ConstantChoice.neighbourDepth, hbd]
  have htri : ∀ j, cornerInTriangle .horizontal (Equiv.refl (Fin 3) j) = cornerInTriangle .horizontal j := fun j => rfl
  have huP := hSI.planePotential_invariant_strictSubharmonic w hp2 hp3
  have hrP : ∀ j, c.terminalDepth < c.neighbourDepth .horizontal j w → pantsEndLogDensity .horizontal (Equiv.refl (Fin 3) j) (conj w) = pantsEndLogDensity .horizontal j w := by
    intro j hj
    have hb := endDepth_pos_of_lt_neighbourDepth hs1 hs3 hj
    simp only [Equiv.refl_apply]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    · rw [pantsEndLogDensity_zero_of_not_isVertical (D := .horizontal) rfl, pantsEndLogDensity_zero_of_not_isVertical (D := .horizontal) rfl, huP.2.1]; simp [logNorm]
    · rw [pantsEndLogDensity_one_of_not_isVertical (D := .horizontal) rfl hw1', pantsEndLogDensity_one_of_not_isVertical (D := .horizontal) rfl hp2, huP.2.1]; simp [logNorm]
    · have hX : localCoordAtOne w ≠ 0 := by
        apply ne_zero_of_logNorm_ne_zero; simp [endDepth, isVertical] at hb; linarith
      have hX' : localCoordAtOne (conj w) ≠ 0 := by rw [localCoordAtOne_conj]; simpa using hX
      obtain ⟨h1, h2⟩ := ne_zero_of_localCoordAtOne_ne_zero hX
      obtain ⟨h1', h2'⟩ := ne_zero_of_localCoordAtOne_ne_zero hX'
      rw [pantsEndLogDensity_two _ h1' h2', pantsEndLogDensity_two _ h1 h2, huP.2.1]
      have : (2 : ℂ) / ((conj w + 1) * (conj w - 1)) = conj (2 / ((w + 1) * (w - 1))) := by
        simp [map_div₀, map_ofNat]
      rw [this, logNorm_conj]
  obtain ⟨hlt, huB⟩ := triangularEndDepthSum_basePotential_perm (scaleParameter c g.depth) .horizontal .horizontal (Equiv.refl _) w (conj w) hs3 hlb htri hrP
  have hgam : ∀ w, rampedDepthCorrection c.initialDepth .horizontal w = -(c.neighbourDepth .horizontal 1 w) / 2 := fun w => by simp [rampedDepthCorrection, isVertical, ConstantChoice.neighbourDepth]
  have hraw : ∀ p : ComplexTwoSpace, tubeLogWeight c.initialDepth .horizontal p = -logNorm p.1 - c.neighbourDepth .horizontal 1 p.2 / 2 := fun p => by
    simp [tubeLogWeight, faceMultiplicity, isVertical, hgam]; ring
  have hltw : c.triangularEndDepthSum .horizontal w = c.neighbourDepth .horizontal 1 w := by simp [ConstantChoice.triangularEndDepthSum, cornerInTriangle, Fin.sum_univ_three]
  have hlgW : logNorm (g.normalizedHorizontalGluingMap p).1 = -2 * g.depth - logNorm p.1 := by
    rw [hW1', logNorm_div (neg_ne_zero.2 (pow_ne_zero 2 (expNegDepth_ne_zero g))) (by simpa using hp1), logNorm_neg, logNorm_sq, logNorm_expNegDepth,
      logNorm_conj]; ring
  have hR1 : tubeLogWeight c.initialDepth .horizontal (g.normalizedHorizontalGluingMap p) = 2 * g.depth - (tubeLogWeight c.initialDepth .horizontal p + c.triangularEndDepthSum .horizontal w) := by
    rw [hraw, hraw, hW2, hlgW, hltw]
    have := hlb 1; simp only [Equiv.refl_apply] at this; rw [this]; ring
  have hs := selfInteractionTerm_add_farInteractionTerm_symm hP hA hL ha0 ha1 hb0 hb1
  simp only [ConstantChoice.tubeModelPotential, volumeFormPullback]
  rw [hR1, hW2, hlt]
  have e : 2 * g.depth - (tubeLogWeight c.initialDepth .horizontal p + c.triangularEndDepthSum .horizontal w) + c.triangularEndDepthSum .horizontal w = 2 * g.depth - tubeLogWeight c.initialDepth .horizontal p := by ring
  rw [e, hlj, hlgW]
  simp only [scaleParameter] at *
  linarith [hs, huB, huP.2.1]

end MonopoleEquations.FoldingMapLogDeterminant
