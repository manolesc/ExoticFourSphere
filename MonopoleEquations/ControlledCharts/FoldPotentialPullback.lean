import MonopoleEquations.ControlledCharts.FoldConstantInequalities
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldChartGluing
open MonopoleEquations MonopoleEquations.BubbleGluing

lemma logNorm_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a * b) = logNorm a + logNorm b := by
  unfold logNorm; rw [norm_mul, Real.log_mul (by simpa using ha) (by simpa using hb)]
lemma logNorm_div {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : logNorm (a / b) = logNorm a - logNorm b := by
  unfold logNorm; rw [norm_div, Real.log_div (by simpa using ha) (by simpa using hb)]
lemma logNorm_neg (a : ℂ) : logNorm (-a) = logNorm a := by unfold logNorm; rw [norm_neg]
lemma logNorm_conj (a : ℂ) : logNorm (conj a) = logNorm a := by unfold logNorm; rw [Complex.norm_conj]
lemma logNorm_pow (a : ℂ) (n : ℕ) : logNorm (a ^ n) = n * logNorm a := by unfold logNorm; rw [norm_pow, Real.log_pow]
lemma logNorm_expNegDepth (g : GluingData) : logNorm (g.expNegDepth : ℂ) = -g.depth := by
  unfold logNorm GluingData.expNegDepth; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.log_exp]
lemma expNegDepth_ne_zero (g : GluingData) : (g.expNegDepth : ℂ) ≠ 0 := by
  unfold GluingData.expNegDepth; exact_mod_cast (Real.exp_pos _).ne'

lemma selfInteractionTerm_add_farInteractionTerm_comm [Fact ProfileFunctionProperties] {A L a b : ℝ} (hA : 0 < A) (hL : 0 < L) (ha : -A < a) (ha' : a < 2 * L + A)
    (hb : -A < b) (hb' : b < 2 * L + A) :
    selfInteractionTerm A (2 * L + 2 * A)⁻¹ a + farInteractionTerm A (2 * L + 2 * A)⁻¹ (2 * L - b) =
      selfInteractionTerm A (2 * L + 2 * A)⁻¹ b + farInteractionTerm A (2 * L + 2 * A)⁻¹ (2 * L - a) := by
  have hP := (Fact.out : ProfileFunctionProperties)
  have hM : 0 < 2 * L + 2 * A := by linarith
  have ht : 0 < (2 * L + 2 * A)⁻¹ := inv_pos.mpr hM
  have key : ∀ x, -A < x → x < 2 * L + A → 0 < A + x ∧ (2 * L + 2 * A)⁻¹ * (A + x) < 1 := by
    intro x h1 h2
    refine ⟨by linarith, ?_⟩
    rw [inv_mul_lt_iff₀ hM]; linarith
  have htA : (2 * L + 2 * A)⁻¹ * A < 1 := by rw [inv_mul_lt_iff₀ hM]; linarith
  rw [hP.ownTerm_eq_sub_profile A _ a hA ht htA (key a ha ha').1 (key a ha ha').2,
    hP.ownTerm_eq_sub_profile A _ b hA ht htA (key b hb hb').1 (key b hb hb').2]
  unfold farInteractionTerm
  have e : ∀ x, 1 - (2 * L + 2 * A)⁻¹ * (A + (2 * L - x)) = (2 * L + 2 * A)⁻¹ * (A + x) := by
    intro x; field_simp; ring
  rw [e a, e b]
  ring

section
variable {c : ConstantChoice} (hc : ConstantInequalities c)
include hc

lemma tubeModelPotential_eq_pullbackPotential_conjFoldLargeSnd [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact ProfileFunctionProperties] (g : GluingData) (hL : 0 < g.depth) {P : ComplexTwoSpace}
    (h1 : P.1 ≠ 0) (h2 : P.2 ≠ 0) (hw : c.terminalDepth + 1 < logNorm P.2)
    (r1 : -c.lengthOffset < -logNorm P.1 - logNorm P.2) (r2 : -logNorm P.1 - logNorm P.2 < 2 * g.depth + c.lengthOffset)
    (r3 : -c.lengthOffset < 2 * g.depth - logNorm P.2 + logNorm P.1) (r4 : 2 * g.depth - logNorm P.2 + logNorm P.1 < 2 * g.depth + c.lengthOffset) :
    c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg P = volumeFormPullback (c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg) (conjFoldLargeSnd g) P := by
  have hA : 0 < c.lengthOffset := by have := hc.one_le_lengthOffset; linarith
  have c1 : conj P.1 ≠ 0 := by simpa using h1
  have c2 : conj P.2 ≠ 0 := by simpa using h2
  have hq2 : -(g.expNegDepth : ℂ) ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (expNegDepth_ne_zero g))
  have l1 : logNorm (conjFoldLargeSnd g P).1 = -2 * g.depth + logNorm P.2 - logNorm P.1 := by
    simp only [conjFoldLargeSnd]
    rw [logNorm_div (mul_ne_zero hq2 c2) c1, logNorm_mul hq2 c2, logNorm_neg, logNorm_pow, logNorm_conj, logNorm_conj, logNorm_expNegDepth]
    push_cast; ring
  have w2 : (conjFoldLargeSnd g P).2 ≠ 0 := by simp only [conjFoldLargeSnd]; exact neg_ne_zero.mpr (inv_ne_zero c2)
  have l2 : logNorm (conjFoldLargeSnd g P).2 = -logNorm P.2 := by
    simp only [conjFoldLargeSnd]; rw [logNorm_neg, logNorm_inv, logNorm_conj]
  have lJ : logNorm ((g.expNegDepth : ℂ) ^ 2 / (P.1 ^ 2 * P.2)) = -2 * g.depth - 2 * logNorm P.1 - logNorm P.2 := by
    rw [logNorm_div (pow_ne_zero _ (expNegDepth_ne_zero g)) (mul_ne_zero (pow_ne_zero _ h1) h2),
      logNorm_mul (pow_ne_zero _ h1) h2, logNorm_pow, logNorm_pow, logNorm_expNegDepth]
    push_cast; ring
  have hw' : logNorm (conjFoldLargeSnd g P).2 < -(c.terminalDepth + 1) := by rw [l2]; linarith
  unfold volumeFormPullback
  rw [logAbsDetFDeriv_conj_comp_eq_two_mul_logNorm (conjFoldLargeSnd_eq_comp g) (analyticAt_foldLargeSnd g h1 h2), complexDerivDet_foldLargeSnd g h1 h2, lJ]
  unfold ConstantChoice.tubeModelPotential
  rw [tubeLogWeight_horizontalNeg_of_lt_logNorm_snd hc hw, tubeLogWeight_horizontalNeg_of_logNorm_snd_lt hc hw', triangularEndDepthSum_horizontalNeg_of_lt_logNorm hc hw, triangularEndDepthSum_horizontalNeg_of_logNorm_lt hc hw', basePotential_horizontalNeg_of_lt_logNorm hc _ h2 hw,
    basePotential_horizontalNeg_of_logNorm_lt hc _ w2 hw', l1, l2]
  have key := selfInteractionTerm_add_farInteractionTerm_comm (A := c.lengthOffset) (L := g.depth) (a := -logNorm P.1 - logNorm P.2) (b := 2 * g.depth - logNorm P.2 + logNorm P.1)
    hA hL r1 r2 r3 r4
  unfold scaleParameter
  rw [show 2 * g.depth + 2 * c.lengthOffset = 2 * g.depth + 2 * c.lengthOffset from rfl]
  ring_nf at key ⊢
  linarith

lemma tubeModelPotential_eq_pullbackPotential_conjFoldSmallSnd [Fact OrthogonalComplexStructureFacts] [Fact HolomorphicMapCalculus] [Fact LogAbsDetFDerivPullbackProperties] [Fact ProfileFunctionProperties] (g : GluingData) (hL : 0 < g.depth) {P : ComplexTwoSpace}
    (h1 : P.1 ≠ 0) (h2 : P.2 ≠ 0) (hw : logNorm P.2 < -(c.terminalDepth + 1))
    (r1 : -c.lengthOffset < -logNorm P.1) (r2 : -logNorm P.1 < 2 * g.depth + c.lengthOffset)
    (r3 : -c.lengthOffset < 2 * g.depth + logNorm P.1 + 2 * logNorm P.2) (r4 : 2 * g.depth + logNorm P.1 + 2 * logNorm P.2 < 2 * g.depth + c.lengthOffset) :
    c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg P = volumeFormPullback (c.tubeModelPotential (scaleParameter c g.depth) .horizontalNeg) (conjFoldSmallSnd g) P := by
  have hA : 0 < c.lengthOffset := by have := hc.one_le_lengthOffset; linarith
  have c1 : conj P.1 ≠ 0 := by simpa using h1
  have c2 : conj P.2 ≠ 0 := by simpa using h2
  have hq2 : (g.expNegDepth : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (expNegDepth_ne_zero g)
  have l1 : logNorm (conjFoldSmallSnd g P).1 = -2 * g.depth - logNorm P.1 - logNorm P.2 := by
    simp only [conjFoldSmallSnd]
    rw [logNorm_div hq2 (mul_ne_zero c1 c2), logNorm_mul c1 c2, logNorm_pow, logNorm_conj, logNorm_conj, logNorm_expNegDepth]
    push_cast; ring
  have w2 : (conjFoldSmallSnd g P).2 ≠ 0 := by simp only [conjFoldSmallSnd]; exact neg_ne_zero.mpr (inv_ne_zero c2)
  have l2 : logNorm (conjFoldSmallSnd g P).2 = -logNorm P.2 := by
    simp only [conjFoldSmallSnd]; rw [logNorm_neg, logNorm_inv, logNorm_conj]
  have lJ : logNorm (-(g.expNegDepth : ℂ) ^ 2 / (P.1 ^ 2 * P.2 ^ 3)) = -2 * g.depth - 2 * logNorm P.1 - 3 * logNorm P.2 := by
    rw [logNorm_div (neg_ne_zero.mpr hq2) (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)), logNorm_neg,
      logNorm_mul (pow_ne_zero _ h1) (pow_ne_zero _ h2), logNorm_pow, logNorm_pow, logNorm_pow, logNorm_expNegDepth]
    push_cast; ring
  have hw' : c.terminalDepth + 1 < logNorm (conjFoldSmallSnd g P).2 := by rw [l2]; linarith
  unfold volumeFormPullback
  rw [logAbsDetFDeriv_conj_comp_eq_two_mul_logNorm (conjFoldSmallSnd_eq_comp g) (analyticAt_foldSmallSnd g h1 h2), complexDerivDet_foldSmallSnd g h1 h2, lJ]
  unfold ConstantChoice.tubeModelPotential
  rw [tubeLogWeight_horizontalNeg_of_logNorm_snd_lt hc hw, tubeLogWeight_horizontalNeg_of_lt_logNorm_snd hc hw', triangularEndDepthSum_horizontalNeg_of_logNorm_lt hc hw, triangularEndDepthSum_horizontalNeg_of_lt_logNorm hc hw', basePotential_horizontalNeg_of_logNorm_lt hc _ h2 hw,
    basePotential_horizontalNeg_of_lt_logNorm hc _ w2 hw', l1, l2]
  have key := selfInteractionTerm_add_farInteractionTerm_comm (A := c.lengthOffset) (L := g.depth) (a := -logNorm P.1) (b := 2 * g.depth + logNorm P.1 + 2 * logNorm P.2)
    hA hL r1 r2 r3 r4
  unfold scaleParameter
  ring_nf at key ⊢
  linarith
end

end MonopoleEquations.FoldChartGluing
