import MonopoleEquations.CuspNeckDensities.InitialDensityOnNeck
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.PotentialSmoothness
noncomputable section
namespace MonopoleEquations.PeriodicInitialDensity

lemma exp_neg_le_one_div_one_add {x : ℝ} (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
  rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])

lemma norm_lt_exp_of_logNorm_lt {z : ℂ} (hz : z ≠ 0) {a : ℝ} (h : logNorm z < a) : ‖z‖ < Real.exp a := by
  rw [← Real.exp_log (norm_pos_iff.2 hz)]; exact Real.exp_lt_exp.2 h

lemma logNorm_lt_of_norm_lt_exp {z : ℂ} (hz : z ≠ 0) {a : ℝ} (h : ‖z‖ < Real.exp a) : logNorm z < a := by
  have := Real.log_lt_log (norm_pos_iff.2 hz) h; rwa [Real.log_exp] at this

lemma le_of_le_smoothRamp {a s b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (h : b ≤ smoothRamp a s) : b ≤ s := by
  by_cases hs : s ≤ a
  · rw [smoothRamp_of_le hs] at h; linarith
  · have h1 := Real.smoothTransition.le_one (s - a)
    have : smoothRamp a s ≤ s := by
      simp only [smoothRamp]; nlinarith
    linarith

lemma int_eq_neg_one_or_zero_or_one_of_abs_lt {j : ℤ} {l x : ℝ} (hl : 0 < l) (h1 : -(l / 2) ≤ x - j * l) (h2 : x - j * l ≤ l / 2) (hx : |x| < 3 / 4 * l) :
    j = -1 ∨ j = 0 ∨ j = 1 := by
  have hx' := abs_lt.1 hx
  have a : (j : ℝ) < 2 := by
    by_contra h; push_neg at h; nlinarith [mul_le_mul_of_nonneg_right h hl.le]
  have b : (-2 : ℝ) < j := by
    by_contra h; push_neg at h; nlinarith [mul_le_mul_of_nonneg_right h hl.le]
  have a' : j < 2 := by exact_mod_cast a
  have b' : -2 < j := by exact_mod_cast b
  omega

lemma triangularEndDepthSum_horizontalNeg (c : ConstantChoice) (w : ℂ) : c.triangularEndDepthSum .horizontalNeg w = c.neighbourDepth .horizontalNeg 0 w + c.neighbourDepth .horizontalNeg 1 w := by
  simp [ConstantChoice.triangularEndDepthSum, Fin.sum_univ_three, cornerInTriangle]

section
variable [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold]

theorem initialDensity_eq_basePotentialNeck [Fact ProfileFunctionProperties] (P : LengthIndependentData) (hP : P.IsAdmissible) : ∀ l t, P.baseModulus / 2 < l → ∀ W ∈ offPunctures l, ‖W‖ < 1 →
    -(3 / 2 * l) < logNorm (localCoordAtOne (twistCoordOfLog l W)) → l / 2 < -logNorm (localCoordAtOne (exp W)) ∨ W = 0 →
    initialDensity P.constants l t W = basePotentialNeck P.constants t (scaleOfModulus P.constants l) (conj (twistCoordOfLog l W)) + 2 * logNorm (deriv (twistCoordOfLog l) W) := by
  intro l t hl W hS hW h _
  have hc := admissibleConstants_of_isAdmissible P hP
  have hl10 : 10 < l := by nlinarith [hP.hundred_mul_terminalDepth_add_lengthOffset_le, hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth, hc.one_le_lengthOffset]
  have hr := latticeReduce_eq_self_of_norm_lt (by linarith : (4:ℝ) ≤ l) (z := W) (by linarith)
  by_cases h0 : W = 0
  · have hB : OnBubbleSide l W := by
      refine ⟨by rw [hr, h0]; norm_num, ?_⟩
      rw [hr, h0]; simp [localCoordAtOne]; exact Real.exp_pos _
    rw [initialDensity_of_onBubbleSide hB, hr]
  obtain ⟨-, he, hζ⟩ := exp_ne_one_and_add_one_ne_zero_of_norm_lt (by linarith) h0
  obtain ⟨h1, -⟩ := add_one_ne_zero_and_sub_one_ne_zero_of_mem_offPunctures hl10 hW hS
  have hlgη := logNorm_exp_mul l hζ
  have hη : (Real.exp (2 * l) : ℂ) * localCoordAtOne (exp W) ≠ 0 := mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') hζ
  have hv : twistCoordOfLog l W = twistCoordinate ((Real.exp (2 * l) : ℂ) * localCoordAtOne (exp W)) := rfl
  have hL : l / 2 < -logNorm (localCoordAtOne (exp W)) := by
    rw [hv, localCoordAtOne_twistCoordinate hη h1, neg_div, logNorm_neg, one_div, logNorm_inv, hlgη] at h; linarith
  by_cases hB : OnBubbleSide l W
  · rw [initialDensity_of_onBubbleSide hB, hr]
  · rw [initialDensity_of_not_onBubbleSide hB, hr]
    have hsz : ‖localCoordAtOne (exp W)‖ < Real.exp (-(l / 2)) := norm_lt_exp_of_logNorm_lt hζ (by linarith)
    have hW2 : ‖W‖ < 1 / 2 := by
      have := ((Fact.out : TwoArtanhHalfProperties).norm_localCoord_exp_bounds W hW.le).1
      have e5 := exp_neg_le_one_div_one_add (x := l / 2) (by linarith)
      have e6 : 1 / (1 + l / 2) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hLl : -logNorm (localCoordAtOne (exp W)) ≤ l := by
      by_contra hcon; push_neg at hcon
      apply hB; refine ⟨by rw [hr]; exact hW2, ?_⟩
      rw [hr]; exact norm_lt_exp_of_logNorm_lt hζ (by linarith)
    rw [basePotential_horizontalDeck_exp_add_re_eq_near_bubble hc _ he hζ (le_trans (Complex.abs_re_le_norm W) hW.le) (by linarith [hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth, hc.one_le_lengthOffset, hP.hundred_mul_terminalDepth_add_lengthOffset_le]),
      basePotentialNeck_twistCoordOfLog_eq_neckProfile hc t (scaleOfModulus P.constants l) l he hζ h1
        (le_trans (abs_logNorm_twistCoordinate_le_one (three_le_norm_of_two_le_logNorm (by rw [hlgη]; linarith))) (by norm_num))
        (by linarith [hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth, hc.one_le_lengthOffset, hP.hundred_mul_terminalDepth_add_lengthOffset_le])]
    have := selfInteractionTerm_add_farInteractionTerm_reflect (A := P.constants.lengthOffset) (l := l) (x := -logNorm (localCoordAtOne (exp W))) (Fact.out : ProfileFunctionProperties) (by linarith [hc.one_le_lengthOffset])
      (by linarith) (by linarith) (by linarith)
    rw [show 2 * l + logNorm (localCoordAtOne (exp W)) = 2 * l - -logNorm (localCoordAtOne (exp W)) by ring]
    simp only [scaleOfModulus] at this ⊢
    rw [this]

theorem initialDensity_eq_basePotential_horizontalDeck [Fact ProfileFunctionProperties] (P : LengthIndependentData) (hP : P.IsAdmissible) : ∀ l t, P.baseModulus / 2 < l → ∀ W : ℂ, |W.re| < 3 / 4 * l → exp W ≠ 1 →
    -(3 / 2 * l) < logNorm (localCoordAtOne (exp W)) → initialDensity P.constants l t W = P.constants.basePotential (scaleOfModulus P.constants l) .horizontalDeck (exp W) + 2 * W.re := by
  intro l t hl W hre he1 hlg
  have hc := admissibleConstants_of_isAdmissible P hP
  have hl10 : 10 < l := by nlinarith [hP.hundred_mul_terminalDepth_add_lengthOffset_le, hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth, hc.one_le_lengthOffset]
  have hl4 : (4 : ℝ) ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  have hbig : 2 * (P.constants.terminalDepth + 1) ≤ l / 2 := by nlinarith [hP.hundred_mul_terminalDepth_add_lengthOffset_le, hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth, hc.one_le_lengthOffset]
  obtain ⟨hb, -⟩ := abs_latticeReduce_re_le_and_abs_im_le hl4 W
  have hd := eq_latticeReduce_add_latticePoint l W
  set V := latticeReduce l W with hVdef
  set j := realLatticeIndex l W
  set k := imagLatticeIndex W
  have hreW : W.re = V.re + j * l := by
    conv_lhs => rw [hd]
    simp [latticePoint_re]
  have hj := int_eq_neg_one_or_zero_or_one_of_abs_lt (j := j) (x := W.re) hl0 (by rw [hreW]; linarith [(abs_le.1 hb).1])
    (by rw [hreW]; linarith [(abs_le.1 hb).2]) hre
  have hre' := abs_lt.1 hre
  have hb' := abs_le.1 hb
  rcases hj with hj | hj | hj
  rotate_left
  · rw [hj] at hd hreW
    simp only [Int.cast_zero, zero_mul, add_zero] at hreW
    have hexp : exp W = exp V := by
      rw [hd]; simp [rectangularLatticePoint, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I]
    by_cases hB : OnBubbleSide l W
    · obtain ⟨hB1, hB2⟩ := hB
      have hV_ne : V ≠ 0 := by intro h0; apply he1; rw [hexp, h0, Complex.exp_zero]
      obtain ⟨-, he, hζ⟩ := exp_ne_one_and_add_one_ne_zero_of_norm_lt (by linarith) hV_ne
      have hlgη := logNorm_exp_mul l hζ
      rw [hexp] at hlg
      have hL : l < -logNorm (localCoordAtOne (exp V)) := by have := logNorm_lt_of_norm_lt_exp hζ hB2; linarith
      rw [initialDensity_of_onBubbleSide ⟨hB1, hB2⟩]
      have h1 := (two_mul_add_one_ne_zero_and_sub_one_ne_zero_of_logNorm_ne (l := l) (z := localCoordAtOne (exp V)) (by
        rw [hlgη]; linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)])).1
      rw [basePotentialNeck_twistCoordOfLog_eq_neckProfile hc t (scaleOfModulus P.constants l) l he hζ h1
        (le_trans (abs_logNorm_twistCoordinate_le_one (three_le_norm_of_two_le_logNorm (by rw [hlgη]; linarith))) (by norm_num)) (by linarith),
        hexp, hreW, basePotential_horizontalDeck_exp_add_re_eq_near_bubble hc _ he hζ (le_trans (Complex.abs_re_le_norm V) (by linarith)) (by linarith)]
      have := selfInteractionTerm_add_farInteractionTerm_reflect (A := P.constants.lengthOffset) (l := l) (x := -logNorm (localCoordAtOne (exp V))) (Fact.out : ProfileFunctionProperties) (by linarith [hc.one_le_lengthOffset])
        hl0 (by linarith) (by linarith)
      rw [show 2 * l + logNorm (localCoordAtOne (exp V)) = 2 * l - -logNorm (localCoordAtOne (exp V)) by ring]
      simp only [scaleOfModulus] at this ⊢
      rw [this]
    · rw [initialDensity_of_not_onBubbleSide hB, hexp, hreW]
  all_goals
    have hnb : ¬ OnBubbleSide l W := by
      intro hB
      obtain ⟨a, b⟩ := abs_lt.1 (lt_of_le_of_lt (Complex.abs_re_le_norm V) hB.1)
      rw [hj] at hreW; simp at hreW
      linarith [hre'.1, hre'.2]
    rw [initialDensity_of_not_onBubbleSide hnb]
    rw [hj] at hreW; simp at hreW
  · have hV : V.re = W.re - l := by linarith
    have e1 : |V.re| = -V.re := abs_of_neg (by linarith)
    have e2 : |W.re| = W.re := abs_of_pos (by linarith)
    rw [basePotential_horizontalDeck_exp_add_re_eq_neck hc _ (by rw [e1]; linarith), basePotential_horizontalDeck_exp_add_re_eq_neck hc _ (by rw [e2]; linarith), e1, e2]
    have := selfInteractionTerm_add_farInteractionTerm_reflect (A := P.constants.lengthOffset) (l := l) (x := 2 * W.re) (Fact.out : ProfileFunctionProperties) (by linarith [hc.one_le_lengthOffset]) hl0
      (by linarith) (by linarith)
    rw [show 2 * -V.re = 2 * l - 2 * W.re by linarith]
    simpa [scaleOfModulus] using this
  · have hV : V.re = W.re + l := by linarith
    have e1 : |V.re| = V.re := abs_of_pos (by linarith)
    have e2 : |W.re| = -W.re := abs_of_neg (by linarith)
    rw [basePotential_horizontalDeck_exp_add_re_eq_neck hc _ (by rw [e1]; linarith), basePotential_horizontalDeck_exp_add_re_eq_neck hc _ (by rw [e2]; linarith), e1, e2]
    have := selfInteractionTerm_add_farInteractionTerm_reflect (A := P.constants.lengthOffset) (l := l) (x := 2 * -W.re) (Fact.out : ProfileFunctionProperties) (by linarith [hc.one_le_lengthOffset]) hl0
      (by linarith) (by linarith)
    rw [show 2 * V.re = 2 * l - 2 * -W.re by linarith]
    simpa [scaleOfModulus] using this
end
end MonopoleEquations.PeriodicInitialDensity
