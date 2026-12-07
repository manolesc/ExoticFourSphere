import MonopoleEquations.CuspNeckDensities.InitialDensityNearBubble
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.PotentialSmoothness
noncomputable section
namespace MonopoleEquations.PeriodicInitialDensity

section
variable [Fact TwoArtanhHalfProperties]

lemma eq_of_localCoordAtOne_exp_eq {a b : ℂ} (ha : ‖a‖ < 3) (hb : ‖b‖ < 3) (h : localCoordAtOne (exp a) = localCoordAtOne (exp b)) : a = b := by
  rw [← ((Fact.out : TwoArtanhHalfProperties).twoArtanhHalf_localCoord_exp a ha).1, h, ((Fact.out : TwoArtanhHalfProperties).twoArtanhHalf_localCoord_exp b hb).1]

lemma exp_ne_one_and_add_one_ne_zero_of_norm_lt {W : ℂ} (hW : ‖W‖ < 3) (h0 : W ≠ 0) : exp W ≠ 1 ∧ exp W + 1 ≠ 0 ∧ localCoordAtOne (exp W) ≠ 0 := by
  have key : localCoordAtOne (exp W) ≠ 0 := by
    intro h
    have := ((Fact.out : TwoArtanhHalfProperties).twoArtanhHalf_localCoord_exp W hW).1
    rw [h] at this; simp [twoArtanhHalf] at this; exact h0 this.symm
  refine ⟨fun h => key (by rw [h]; simp [localCoordAtOne]), fun h => key (by rw [localCoordAtOne, h, div_zero]), key⟩

lemma two_mul_add_one_ne_zero_and_sub_one_ne_zero_of_logNorm_ne {l : ℝ} {z : ℂ} (h : logNorm ((Real.exp (2 * l) : ℂ) * z) ≠ -Real.log 2) :
    2 * ((Real.exp (2 * l) : ℂ) * z) + 1 ≠ 0 ∧ 2 * ((Real.exp (2 * l) : ℂ) * z) - 1 ≠ 0 := by
  constructor
  · intro h'; apply h
    rw [show (Real.exp (2 * l) : ℂ) * z = -1 / 2 by linear_combination h' / 2]
    simp [logNorm, Real.log_inv]
  · intro h'; apply h
    rw [show (Real.exp (2 * l) : ℂ) * z = 1 / 2 by linear_combination h' / 2]
    simp [logNorm, Real.log_inv]

lemma three_le_norm_of_two_le_logNorm {l : ℝ} {z : ℂ} (h : 2 ≤ logNorm ((Real.exp (2 * l) : ℂ) * z)) : 3 ≤ ‖(Real.exp (2 * l) : ℂ) * z‖ := by
  have hp : 0 < ‖(Real.exp (2 * l) : ℂ) * z‖ := by
    rcases eq_or_ne ((Real.exp (2 * l) : ℂ) * z) 0 with h0 | h0
    · rw [h0] at h; simp [logNorm] at h; linarith
    · exact norm_pos_iff.2 h0
  rw [← Real.exp_log hp]
  calc (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    _ ≤ _ := Real.exp_le_exp.2 h

lemma log_two_lt_one : Real.log 2 < 1 := by
  have := Real.log_two_lt_d9; linarith

theorem initialDensity_eq_of_mem_neck [Fact ProfileFunctionProperties] (P : LengthIndependentData) (hP : P.IsAdmissible) : ∀ l t, P.baseModulus / 2 < l → ∀ W : ℂ, ‖W‖ < 1 → W ≠ 0 →
    P.constants.terminalDepth + 1 ≤ -logNorm (localCoordAtOne (exp W)) → -logNorm (localCoordAtOne (exp W)) ≤ 2 * l - (P.constants.terminalDepth + 1) →
    initialDensity P.constants l t W = selfInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants l) (-logNorm (localCoordAtOne (exp W))) + farInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants l) (-logNorm (localCoordAtOne (exp W))) +
      2 * logNorm (deriv (fun y => localCoordAtOne (exp y)) W / localCoordAtOne (exp W)) := by
  intro l t hl W hW h0 h1 h2
  have hc := admissibleConstants_of_isAdmissible P hP
  have hl4 : 4 ≤ l := by nlinarith [hP.hundred_mul_terminalDepth_add_lengthOffset_le, hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth, hc.one_le_lengthOffset]
  obtain ⟨-, he, hζ⟩ := exp_ne_one_and_add_one_ne_zero_of_norm_lt (by linarith) h0
  have hr := latticeReduce_eq_self_of_norm_lt hl4 (z := W) (by linarith)
  have hlgη := logNorm_exp_mul l hζ
  by_cases hB : OnBubbleSide l W
  · rw [initialDensity_of_onBubbleSide hB, hr]
    have hne := (two_mul_add_one_ne_zero_and_sub_one_ne_zero_of_logNorm_ne (l := l) (z := localCoordAtOne (exp W)) (by rw [hlgη]; linarith [hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)])).1
    rw [basePotentialNeck_twistCoordOfLog_eq_neckProfile hc t (scaleOfModulus P.constants l) l he hζ hne
      (le_trans (abs_logNorm_twistCoordinate_le_one (three_le_norm_of_two_le_logNorm (by rw [hlgη]; linarith [hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth]))) (by norm_num))
      (by linarith)]
    have := selfInteractionTerm_add_farInteractionTerm_reflect (A := P.constants.lengthOffset) (l := l) (x := -logNorm (localCoordAtOne (exp W))) (Fact.out : ProfileFunctionProperties) (by linarith [hc.one_le_lengthOffset])
      (by linarith) (by linarith [hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth]) (by linarith [hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth])
    rw [show 2 * l + logNorm (localCoordAtOne (exp W)) = 2 * l - -logNorm (localCoordAtOne (exp W)) by ring]
    simp only [scaleOfModulus] at this ⊢
    rw [this]
  · rw [initialDensity_of_not_onBubbleSide hB, hr]
    exact basePotential_horizontalDeck_exp_add_re_eq_near_bubble hc _ he hζ (le_trans (Complex.abs_re_le_norm W) hW.le) h1

theorem half_lt_neg_logNorm_or_eq_zero (P : LengthIndependentData) (hP : P.IsAdmissible) : ∀ l, P.baseModulus / 2 < l → ∀ W ∈ offPunctures l, ‖W‖ < 1 → -(6 / 5 * l) < logNorm (localCoordAtOne (twistCoordOfLog l W)) →
    l / 2 < -logNorm (localCoordAtOne (exp W)) ∨ W = 0 := by
  intro l hl W _ hW h
  have hc := admissibleConstants_of_isAdmissible P hP
  have hl4 : 10 ≤ l := by nlinarith [hP.hundred_mul_terminalDepth_add_lengthOffset_le, hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth, hc.one_le_lengthOffset]
  by_cases h0 : W = 0
  · exact Or.inr h0
  left
  obtain ⟨-, -, hζ⟩ := exp_ne_one_and_add_one_ne_zero_of_norm_lt (by linarith) h0
  have hlgη := logNorm_exp_mul l hζ
  have hv : twistCoordOfLog l W = twistCoordinate ((Real.exp (2 * l) : ℂ) * localCoordAtOne (exp W)) := rfl
  by_cases h1 : 2 * ((Real.exp (2 * l) : ℂ) * localCoordAtOne (exp W)) + 1 = 0
  · have : logNorm ((Real.exp (2 * l) : ℂ) * localCoordAtOne (exp W)) = -Real.log 2 := by
      rw [show (Real.exp (2 * l) : ℂ) * localCoordAtOne (exp W) = -1 / 2 by linear_combination h1 / 2]
      simp [logNorm, Real.log_inv]
    have := log_two_lt_one; have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    linarith
  · have hη : (Real.exp (2 * l) : ℂ) * localCoordAtOne (exp W) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') hζ
    rw [hv, localCoordAtOne_twistCoordinate hη h1, neg_div, logNorm_neg, one_div, logNorm_inv, hlgη] at h
    linarith

section
variable [Fact PunctureEstimatesHold]

lemma norm_puncturePos_lt_one {l : ℝ} (hl : 10 < l) : ‖((puncturePos l : ℝ) : ℂ)‖ < 1 := by
  have hp := (Fact.out : PunctureEstimatesHold) l hl
  have h1 := hp.puncturePos_bounds
  have h2 : Real.exp (-(2 * l)) < 1 := (Real.exp_lt_exp.2 (by linarith : -(2 * l) < 0)).trans_eq Real.exp_zero
  have h3 : 0 ≤ puncturePos l := le_trans (by positivity) h1.1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h3]; linarith [h1.2]

lemma add_one_ne_zero_and_sub_one_ne_zero_of_mem_offPunctures {l : ℝ} (hl : 10 < l) {W : ℂ} (hW : ‖W‖ < 1) (hS : W ∈ offPunctures l) :
    2 * ((Real.exp (2 * l) : ℂ) * localCoordAtOne (exp W)) + 1 ≠ 0 ∧ 2 * ((Real.exp (2 * l) : ℂ) * localCoordAtOne (exp W)) - 1 ≠ 0 := by
  have hl4 : 4 ≤ l := by linarith
  have hr := latticeReduce_eq_self_of_norm_lt hl4 (z := W) (by linarith)
  have hS' : W ≠ (puncturePos l : ℂ) ∧ W ≠ -(puncturePos l : ℂ) := by
    have := hS; simp only [offPunctures, Set.mem_setOf_eq, hr] at this; exact this
  have hp := (Fact.out : PunctureEstimatesHold) l hl
  have hps := norm_puncturePos_lt_one hl
  have hE : (2 * (Real.exp (2 * l) : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast (Real.exp_pos _).ne')
  have c1r : Real.exp (-(2 * l)) / 2 * (2 * Real.exp (2 * l)) = 1 := by
    rw [Real.exp_neg]; field_simp
  have c1 : (((Real.exp (-(2 * l)) / 2) : ℝ) : ℂ) * (2 * (Real.exp (2 * l) : ℂ)) = 1 := by exact_mod_cast c1r
  constructor
  · intro h
    apply hS'.2
    apply eq_of_localCoordAtOne_exp_eq (by linarith) (by rw [norm_neg]; linarith)
    rw [hp.localCoordAtOne_exp_puncturePos.2]
    apply mul_right_cancel₀ hE
    linear_combination h + c1
  · intro h
    apply hS'.1
    apply eq_of_localCoordAtOne_exp_eq (by linarith) (by linarith)
    rw [hp.localCoordAtOne_exp_puncturePos.1]
    apply mul_right_cancel₀ hE
    linear_combination h - c1

end

end
end MonopoleEquations.PeriodicInitialDensity
