import MonopoleEquations.CuspNeckDensities.InitialDensityBasePotential
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.PotentialSmoothness
noncomputable section
namespace MonopoleEquations.PeriodicInitialDensity

section
variable [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold]

theorem initialDensity_eq_cuspDensity_latticeReduce (P : LengthIndependentData) (hP : P.IsAdmissible) : ∀ l t, P.baseModulus / 2 < l → ∀ W ∈ offPunctures l, P.constants.terminalDepth + 1 ≤ cuspDepth P.constants l W →
    initialDensity P.constants l t W = cuspDensity P.constants l t (latticeReduce l W) := by
  intro l t hl W hS hbe
  have hc := admissibleConstants_of_isAdmissible P hP
  have hl10 : 10 < l := by nlinarith [hP.hundred_mul_terminalDepth_add_lengthOffset_le, hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth, hc.one_le_lengthOffset]
  have hl4 : (4:ℝ) ≤ l := by linarith
  have hs3 : 0 < P.constants.terminalDepth := by linarith [hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth]
  have hA : P.constants.lengthOffset ≠ 0 := by linarith [hc.one_le_lengthOffset]
  set V := latticeReduce l W with hVdef
  have hsm : ‖V‖ < 1 / 2 := by
    by_contra h; simp only [cuspDepth, ← hVdef, h, if_false] at hbe; linarith
  have hbe' : cuspDepth P.constants l W = P.constants.triangularEndDepthSum .horizontalNeg (conj (twistCoordOfLog l V)) := by simp only [cuspDepth, ← hVdef, hsm, if_true]
  rw [hbe', triangularEndDepthSum_horizontalNeg] at hbe
  have hrV : latticeReduce l V = V := latticeReduce_eq_self_of_norm_lt hl4 (by linarith)
  have hSV : V ∈ offPunctures l := by
    have := hS; simp only [offPunctures, Set.mem_setOf_eq] at this ⊢; rw [hrV]; exact this
  set w := conj (twistCoordOfLog l V) with hw
  have hlw : logNorm w = logNorm (twistCoordOfLog l V) := logNorm_conj _
  have hD : isVertical .horizontalNeg = false := rfl
  have hact : (P.constants.neighbourDepth .horizontalNeg 0 w = -2 * logNorm w ∧ P.constants.neighbourDepth .horizontalNeg 1 w = 0 ∧ P.constants.terminalDepth + 1 ≤ -2 * logNorm w) ∨
      (P.constants.neighbourDepth .horizontalNeg 1 w = 2 * logNorm w ∧ P.constants.neighbourDepth .horizontalNeg 0 w = 0 ∧ P.constants.terminalDepth + 1 ≤ 2 * logNorm w) := by
    rcases le_or_gt (logNorm w) 0 with h | h
    · have e1 : P.constants.neighbourDepth .horizontalNeg 1 w = 0 := by rw [neighbourDepth_one_of_not_isVertical hD]; exact smoothRamp_of_le (by linarith [hc.twenty_le_initialDepth])
      rw [e1, add_zero, neighbourDepth_zero_of_not_isVertical hD] at hbe
      have := le_of_le_smoothRamp (by linarith [hc.twenty_le_initialDepth]) (by linarith) hbe
      left; exact ⟨by rw [neighbourDepth_zero_of_not_isVertical hD]; exact smoothRamp_eq_self_of_add_one_le (by linarith [hc.initialDepth_add_two_le_terminalDepth]), e1, this⟩
    · have e0 : P.constants.neighbourDepth .horizontalNeg 0 w = 0 := by rw [neighbourDepth_zero_of_not_isVertical hD]; exact smoothRamp_of_le (by linarith [hc.twenty_le_initialDepth])
      rw [e0, zero_add, neighbourDepth_one_of_not_isVertical hD] at hbe
      have := le_of_le_smoothRamp (by linarith [hc.twenty_le_initialDepth]) (by linarith) hbe
      right; exact ⟨by rw [neighbourDepth_one_of_not_isVertical hD]; exact smoothRamp_eq_self_of_add_one_le (by linarith [hc.initialDepth_add_two_le_terminalDepth]), e0, this⟩
  have hlarge : 2 ≤ |logNorm w| := by
    rcases hact with h | h
    · have := neg_abs_le (logNorm w); linarith [h.2.2, hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth]
    · have := le_abs_self (logNorm w); linarith [h.2.2, hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth]
  have hV_ne : V ≠ 0 := by
    intro h0
    have : w = -1 := by rw [hw, h0]; simp [twistCoordOfLog, localCoordAtOne, twistCoordinate]
    rw [this] at hlarge; simp [logNorm] at hlarge; linarith
  obtain ⟨-, he, hζ⟩ := exp_ne_one_and_add_one_ne_zero_of_norm_lt (by linarith) hV_ne
  obtain ⟨h1, h2⟩ := add_one_ne_zero_and_sub_one_ne_zero_of_mem_offPunctures hl10 (by linarith) hSV
  have hv : twistCoordOfLog l V = twistCoordinate ((Real.exp (2 * l) : ℂ) * localCoordAtOne (exp V)) := rfl
  have hv0 : twistCoordOfLog l V ≠ 0 := by rw [hv]; exact twistCoordinate_ne_zero h1 h2
  have hw0 : w ≠ 0 := by rw [hw]; exact (map_ne_zero _).2 hv0
  have hηs : ‖(Real.exp (2 * l) : ℂ) * localCoordAtOne (exp V)‖ < 3 := by
    by_contra hh; push_neg at hh
    have := abs_logNorm_twistCoordinate_le_one hh; rw [← hv, ← hlw] at this; linarith
  have hB : OnBubbleSide l W := by
    refine ⟨hsm, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hηs
    have e3 : 3 ≤ Real.exp l := by linarith [Real.add_one_le_exp l]
    have e4 : Real.exp (-l) * Real.exp (2 * l) = Real.exp l := by rw [← Real.exp_add]; ring_nf
    have hpos := Real.exp_pos (2 * l)
    by_contra hh; push_neg at hh
    have := mul_le_mul_of_nonneg_right hh hpos.le
    linarith
  rw [initialDensity_of_onBubbleSide hB]
  simp only [← hVdef]
  have hd : deriv (twistCoordOfLog l) V ≠ 0 := by
    rw [(hasDerivAt_twistCoordOfLog l he h1).deriv]
    exact mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero _ h1)) (mul_ne_zero
      (by exact_mod_cast (Real.exp_pos _).ne') (mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero _ he))
        (Complex.exp_ne_zero V)))
  have e2 : P.constants.neighbourDepth .horizontalNeg 2 w = 0 := neighbourDepth_two_eq_zero_of_two_le_abs_logNorm hc hD hw0 hlarge
  simp only [cuspDensity, basePotentialNeck, ← hw, e2, selfInteractionTerm_zero hA, farInteractionTerm_zero, triangularEndDepthSum_horizontalNeg, logNorm_div hd hv0]
  rcases hact with ⟨a0, a1, -⟩ | ⟨a1, a0, -⟩
  · rw [basePotential_eq_of_single_active_end P.constants hs3 hA t .horizontalNeg w 0 (by rw [a0]; linarith [hc.twenty_le_initialDepth]) (by
      intro j' hj'; fin_cases j'
      · exact absurd rfl hj'
      · exact a1
      · exact e2), pantsLogDensity_sub_pantsEndLogDensity_zero hD hw0, a0, a1, hlw]
    simp [cornerInTriangle]; ring
  · rw [basePotential_eq_of_single_active_end P.constants hs3 hA t .horizontalNeg w 1 (by rw [a1]; linarith [hc.twenty_le_initialDepth]) (by
      intro j' hj'; fin_cases j'
      · exact a0
      · exact absurd rfl hj'
      · exact e2), pantsLogDensity_sub_pantsEndLogDensity_one hD hw0, a0, a1, hlw]
    simp [cornerInTriangle]; ring

end
end MonopoleEquations.PeriodicInitialDensity
