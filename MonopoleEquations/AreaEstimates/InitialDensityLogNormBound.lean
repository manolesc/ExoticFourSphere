import MonopoleEquations.AreaEstimates.NeckPotentialBound
open scoped ContDiff Topology Real ComplexConjugate ENNReal
open Set Metric Filter MeasureTheory Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.EndCoordinateAreaEstimates
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

lemma two_mul_abs_logNorm_le_of_neighbourDepth_conj_le {c : ConstantChoice} (hs1 : 0 ≤ c.initialDepth) {v : ℂ} {b : ℝ}
    (hb : c.neighbourDepth .horizontalNeg 0 (conj v) + c.neighbourDepth .horizontalNeg 1 (conj v) ≤ b) : 2 * |logNorm v| ≤ max (c.initialDepth + 1) b := by
  have hD : isVertical .horizontalNeg = false := rfl
  simp only [ConstantChoice.neighbourDepth, endDepth_zero_eq_neg_two_mul_logNorm hD, endDepth_one_eq_two_mul_logNorm hD, logNorm_conj] at hb
  by_contra h
  have h := not_le.mp h
  have hm1 := (le_max_left (c.initialDepth + 1) b).trans_lt h
  have hm2 := (le_max_right (c.initialDepth + 1) b).trans_lt h
  rcases le_total 0 (logNorm v) with h0 | h0
  · rw [abs_of_nonneg h0] at hm1 hm2
    rw [smoothRamp_eq_self_of_add_one_le (by linarith : c.initialDepth + 1 ≤ 2 * logNorm v)] at hb
    have := smoothRamp_nonneg hs1 (-2 * logNorm v); linarith
  · rw [abs_of_nonpos h0] at hm1 hm2
    rw [smoothRamp_eq_self_of_add_one_le (by linarith : c.initialDepth + 1 ≤ -2 * logNorm v)] at hb
    have := smoothRamp_nonneg hs1 (2 * logNorm v); linarith

lemma initialDensity_le_areaConstant_add_logNorm_deriv (P : LengthIndependentData) (hP : P.StandardHypotheses) (hpun : PunctureEstimatesHold) (b t l : ℝ) (ht : P.InScaleRange t) (hl : P.baseModulus ≤ l) (W : ℂ)
    (hW : W ∈ fundamentalRectangle l ∩ offPunctures l ∩ {W | ‖W‖ < 1 ∧ (W = 0 ∨ 2 * l - (P.constants.terminalDepth + 1) ≤ -logNorm (localCoordAtOne (exp W))) ∧
      cuspDepth P.constants l W ≤ b ∧ t * (P.constants.lengthOffset + cuspDepth P.constants l W) ≤ 1 / 2}) :
    ‖W‖ < 1 ∧ W ≠ -puncturePos l ∧ |logNorm (twistCoordOfLog l W)| ≤ (P.constants.initialDepth + 3 + |b|) / 2 ∧ deriv (twistCoordOfLog l) W ≠ 0 ∧
      AnalyticAt ℂ (twistCoordOfLog l) W ∧
      initialDensity P.constants l t W ≤ areaConstant ((P.constants.initialDepth + 3 + |b|) / 2) P.constants.terminalDepth + 4 * profileConstant + 2 * logNorm (deriv (twistCoordOfLog l) W) := by
  obtain ⟨⟨_, hSf⟩, hW1, hcase, hbe, htb⟩ := hW
  have hs1 : (20 : ℝ) ≤ P.constants.initialDepth := hP.isAdmissible.twenty_le_initialDepth
  have hA : (1 : ℝ) ≤ P.constants.lengthOffset := hP.isAdmissible.one_le_lengthOffset
  have hs3 : P.constants.initialDepth + 2 ≤ P.constants.terminalDepth := hP.isAdmissible.initialDepth_add_two_le_terminalDepth
  have hl0 : 100 * (P.constants.terminalDepth + P.constants.lengthOffset) ≤ P.baseModulus := hP.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le
  have pa := hpun l (by linarith)
  have hred := latticeReduce_eq_self_of_norm_lt_one (l := l) (by linarith) hW1
  have hSf' : W ≠ puncturePos l ∧ W ≠ -puncturePos l := by
    have := hSf; simp only [offPunctures, mem_setOf_eq, hred] at this; exact this
  obtain ⟨han, hder, hv1, hv0, hXX⟩ := pa.analyticAt_twistCoordOfLog W (by linarith) hSf'.2
  have hvne : twistCoordOfLog l W ≠ 0 := fun h => hSf'.1 (hv0.mp h)
  have hXv : -logNorm (localCoordAtOne (twistCoordOfLog l W)) ≤ P.constants.terminalDepth + 1 ∧ -(3 / 2 * l) < logNorm (localCoordAtOne (twistCoordOfLog l W)) ∧
      (l / 2 < -logNorm (localCoordAtOne (exp W)) ∨ W = 0) := by
    by_cases h0 : W = 0
    · have hx : localCoordAtOne (twistCoordOfLog l W) = 0 := by rw [h0, twistCoordOfLog_zero]; simp [localCoordAtOne]
      rw [hx]; simp only [logNorm, norm_zero, Real.log_zero]
      exact ⟨by linarith, by linarith, Or.inr h0⟩
    · have hd := hcase.resolve_left h0
      have e := hXX h0
      have en : ‖localCoordAtOne (twistCoordOfLog l W)‖ * ‖localCoordAtOne (exp W)‖ = Real.exp (-(2 * l)) := by
        rw [← norm_mul, e, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hp : 0 < ‖localCoordAtOne (twistCoordOfLog l W)‖ * ‖localCoordAtOne (exp W)‖ := by rw [en]; positivity
      have n1 : ‖localCoordAtOne (twistCoordOfLog l W)‖ ≠ 0 := by intro h; rw [h, zero_mul] at hp; linarith
      have n2 : ‖localCoordAtOne (exp W)‖ ≠ 0 := by intro h; rw [h, mul_zero] at hp; linarith
      have el : logNorm (localCoordAtOne (twistCoordOfLog l W)) + logNorm (localCoordAtOne (exp W)) = -(2 * l) := by
        unfold logNorm; rw [← Real.log_mul n1 n2, en, Real.log_exp]
      exact ⟨by linarith, by linarith, Or.inl (by linarith)⟩
  have hwne : conj (twistCoordOfLog l W) ≠ 0 := by simpa using hvne
  have hw1 : conj (twistCoordOfLog l W) ≠ 1 := by
    intro h; apply hv1; have := congrArg conj h; simpa using this
  have hXw : -logNorm (localCoordAtOne (conj (twistCoordOfLog l W))) ≤ P.constants.terminalDepth + 1 := by rw [localCoordAtOne_conj, logNorm_conj]; exact hXv.1
  have hd1 := halfExpNeg_le_norm_sub_one_of_logNorm_localCoordAtOne (by linarith) hw1 hXw
  have hD : isVertical .horizontalNeg = false := rfl
  have hlgw : logNorm (conj (twistCoordOfLog l W)) = logNorm (twistCoordOfLog l W) := logNorm_conj _
  have ht0 : 0 ≤ t := ht.1
  have htl : t ≤ scaleOfModulus P.constants P.baseModulus := ht.2
  have hR_and : |logNorm (conj (twistCoordOfLog l W))| ≤ (P.constants.initialDepth + 3 + |b|) / 2 ∧
      t * (P.constants.lengthOffset + P.constants.neighbourDepth .horizontalNeg 0 (conj (twistCoordOfLog l W))) ≤ 1 / 2 ∧
      t * (P.constants.lengthOffset + P.constants.neighbourDepth .horizontalNeg 1 (conj (twistCoordOfLog l W))) ≤ 1 / 2 := by
    have n0 := smoothRamp_nonneg (a := P.constants.initialDepth) (by linarith) (endDepth .horizontalNeg 0 (conj (twistCoordOfLog l W)))
    have n1 := smoothRamp_nonneg (a := P.constants.initialDepth) (by linarith) (endDepth .horizontalNeg 1 (conj (twistCoordOfLog l W)))
    by_cases hs : ‖W‖ < 1 / 2
    · have hbW : cuspDepth P.constants l W = P.constants.neighbourDepth .horizontalNeg 0 (conj (twistCoordOfLog l W)) + P.constants.neighbourDepth .horizontalNeg 1 (conj (twistCoordOfLog l W)) := by
        unfold cuspDepth; rw [hred, if_pos hs, triangularEndDepthSum_horizontalNeg]
      rw [hbW] at hbe htb
      have hn := two_mul_abs_logNorm_le_of_neighbourDepth_conj_le (c := P.constants) (by linarith) hbe
      have hmx : max (P.constants.initialDepth + 1) b ≤ P.constants.initialDepth + 1 + |b| :=
        max_le (by linarith [abs_nonneg b]) (by linarith [le_abs_self b])
      refine ⟨by rw [hlgw]; linarith, ?_, ?_⟩
      · have : t * (P.constants.lengthOffset + P.constants.neighbourDepth .horizontalNeg 0 (conj (twistCoordOfLog l W))) ≤
            t * (P.constants.lengthOffset + (P.constants.neighbourDepth .horizontalNeg 0 (conj (twistCoordOfLog l W)) + P.constants.neighbourDepth .horizontalNeg 1 (conj (twistCoordOfLog l W)))) :=
          mul_le_mul_of_nonneg_left (by simp only [ConstantChoice.neighbourDepth] at *; linarith) ht0
        linarith
      · have : t * (P.constants.lengthOffset + P.constants.neighbourDepth .horizontalNeg 1 (conj (twistCoordOfLog l W))) ≤
            t * (P.constants.lengthOffset + (P.constants.neighbourDepth .horizontalNeg 0 (conj (twistCoordOfLog l W)) + P.constants.neighbourDepth .horizontalNeg 1 (conj (twistCoordOfLog l W)))) :=
          mul_le_mul_of_nonneg_left (by simp only [ConstantChoice.neighbourDepth] at *; linarith) ht0
        linarith
    · have hfar := abs_le.mp (abs_logNorm_twistCoordOfLog_le_one (by linarith) pa hW1 (not_lt.mp hs) hSf'.1 hSf'.2)
      have b0 : P.constants.neighbourDepth .horizontalNeg 0 (conj (twistCoordOfLog l W)) ≤ 2 :=
        smoothRamp_le_of_le (by linarith) (by norm_num) (by rw [endDepth_zero_eq_neg_two_mul_logNorm hD, hlgw]; linarith)
      have b1 : P.constants.neighbourDepth .horizontalNeg 1 (conj (twistCoordOfLog l W)) ≤ 2 :=
        smoothRamp_le_of_le (by linarith) (by norm_num) (by rw [endDepth_one_eq_two_mul_logNorm hD, hlgw]; linarith)
      have tt : ∀ x, 0 ≤ x → x ≤ 2 → t * (P.constants.lengthOffset + x) ≤ 1 / 2 := fun x hx0 hx2 =>
        (mul_le_mul_of_nonneg_right htl (by linarith)).trans (scaleOfModulus_mul_le_one_half (by linarith) hx0 (by linarith))
      refine ⟨by rw [hlgw, abs_le]; constructor <;> linarith [abs_nonneg b], tt _ n0 b0, tt _ n1 b1⟩
  have hb2 : P.constants.neighbourDepth .horizontalNeg 2 (conj (twistCoordOfLog l W)) ≤ P.constants.terminalDepth + 1 :=
    smoothRamp_le_of_le (by linarith) (by linarith) (by rw [endDepth_two_eq_neg_logNorm_localCoordAtOne hD]; exact hXw)
  have ht' : scaleOfModulus P.constants l * (P.constants.lengthOffset + P.constants.neighbourDepth .horizontalNeg 2 (conj (twistCoordOfLog l W))) ≤ 1 / 2 :=
    scaleOfModulus_mul_le_one_half (by linarith) (smoothRamp_nonneg (by linarith) _) (by linarith)
  have hUB := basePotentialNeck_le_areaConstant_add (c := P.constants) (by linarith) (by linarith) (by linarith) hwne hR_and.1 hd1 ht0
    (scaleOfModulus_nonneg (by linarith) (by linarith)) hR_and.2.1 hR_and.2.2 ht'
  refine ⟨hW1, hSf'.2, by rw [← hlgw]; exact hR_and.1, hder, han, ?_⟩
  rw [hP.initialDensityProperties.initialDensity_eq_basePotentialNeck_of_near_zero l t (by linarith) W hSf hW1 hXv.2.1 hXv.2.2]
  linarith

end MonopoleEquations.EndCoordinateAreaEstimates
