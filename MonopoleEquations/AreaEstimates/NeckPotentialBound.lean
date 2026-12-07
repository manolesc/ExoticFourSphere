import MonopoleEquations.AreaEstimates.EndCoordinateDeterminantMeasurability
open scoped ContDiff Topology Real ComplexConjugate ENNReal
open Set Metric Filter MeasureTheory Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.EndCoordinateAreaEstimates
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

lemma basePotentialNeck_eq_profileRemainder_add (c : ConstantChoice) (t t' : ℝ) (w : ℂ) : basePotentialNeck c t t' w = profileRemainder c .horizontalNeg w + selfInteractionTerm c.lengthOffset t (c.neighbourDepth .horizontalNeg 0 w) +
    selfInteractionTerm c.lengthOffset t (c.neighbourDepth .horizontalNeg 1 w) + (selfInteractionTerm c.lengthOffset t' (c.neighbourDepth .horizontalNeg 2 w) + farInteractionTerm c.lengthOffset t' (c.neighbourDepth .horizontalNeg 2 w)) := by
  have e0 : cornerInTriangle .horizontalNeg 0 = true := rfl
  have e1 : cornerInTriangle .horizontalNeg 1 = true := rfl
  have e2 : cornerInTriangle .horizontalNeg 2 = false := rfl
  simp only [basePotentialNeck]; rw [basePotential_eq_profileRemainder_add_sum]
  simp only [Fin.sum_univ_three, e0, e1, e2, if_true, Bool.false_eq_true, if_false]; ring

lemma basePotentialNeck_le_areaConstant_add {c : ConstantChoice} (hs1 : 0 ≤ c.initialDepth) (hs3 : 2 ≤ c.terminalDepth) (hA : 0 < c.lengthOffset) {t t' R : ℝ} {w : ℂ}
    (hw : w ≠ 0) (hR : |logNorm w| ≤ R) (h1 : halfExpNeg c.terminalDepth ≤ ‖w - 1‖) (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (h0 : t * (c.lengthOffset + c.neighbourDepth .horizontalNeg 0 w) ≤ 1 / 2) (h1' : t * (c.lengthOffset + c.neighbourDepth .horizontalNeg 1 w) ≤ 1 / 2)
    (h2 : t' * (c.lengthOffset + c.neighbourDepth .horizontalNeg 2 w) ≤ 1 / 2) : basePotentialNeck c t t' w ≤ areaConstant R c.terminalDepth + 4 * profileConstant := by
  have hD : isVertical .horizontalNeg = false := rfl
  rw [basePotentialNeck_eq_profileRemainder_add]
  have := profileRemainder_le_areaConstant hD hs1 hs3 hw hR h1
  have a0 : selfInteractionTerm c.lengthOffset t (c.neighbourDepth .horizontalNeg 0 w) ≤ profileConstant := selfInteractionTerm_le hA ht (smoothRamp_nonneg hs1 _) h0
  have a1 : selfInteractionTerm c.lengthOffset t (c.neighbourDepth .horizontalNeg 1 w) ≤ profileConstant := selfInteractionTerm_le hA ht (smoothRamp_nonneg hs1 _) h1'
  have a2 : selfInteractionTerm c.lengthOffset t' (c.neighbourDepth .horizontalNeg 2 w) + farInteractionTerm c.lengthOffset t' (c.neighbourDepth .horizontalNeg 2 w) ≤ 2 * profileConstant :=
    selfInteractionTerm_add_farInteractionTerm_le hA ht' (smoothRamp_nonneg hs1 _) h2
  linarith

lemma exp_neg_le_one_third_of_two_le {x : ℝ} (hx : 2 ≤ x) : Real.exp (-x) ≤ 1 / 3 := by
  have : Real.exp (-x) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by have := Real.add_one_le_exp (2 : ℝ); linarith
  have : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
  have : (Real.exp 2)⁻¹ ≤ 1 / 3 := by rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  linarith

lemma neg_five_le_log_of_one_sixth_le {x : ℝ} (hx : 1 / 6 ≤ x) : -5 ≤ Real.log x := by
  have h1 : Real.log (1 / 6) ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have h2 : Real.log (1 / 6) = -Real.log 6 := by simp [Real.log_inv]
  have h3 : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  linarith

lemma abs_logNorm_twistCoordOfLog_le_one {l : ℝ} (hl : 10 ≤ l) (pa : LengthIndependentData.PunctureCoordSpec l) {W : ℂ} (hW : ‖W‖ < 1) (hW' : 1 / 2 ≤ ‖W‖)
    (h1 : W ≠ puncturePos l) (h2 : W ≠ -puncturePos l) : |logNorm (twistCoordOfLog l W)| ≤ 1 := by
  obtain ⟨p1, p2⟩ := pa.puncturePos_bounds
  have he := exp_neg_le_one_third_of_two_le (x := 2 * l) (by linarith)
  have hp0 : 0 ≤ puncturePos l := le_trans (by positivity) p1
  have hn : ‖(puncturePos l : ℂ)‖ = puncturePos l := by simp [abs_of_nonneg hp0]
  have d1 : 1 / 6 ≤ ‖W - puncturePos l‖ := by
    have := norm_sub_norm_le W (puncturePos l : ℂ); rw [hn] at this; linarith
  have d2 : 1 / 6 ≤ ‖W + puncturePos l‖ := by
    have := norm_sub_norm_le W (-(puncturePos l : ℂ)); rw [norm_neg, hn, sub_neg_eq_add] at this; linarith
  have g1 := neg_five_le_log_of_one_sixth_le d1
  have g2 := neg_five_le_log_of_one_sixth_le d2
  obtain ⟨c1, c2⟩ := pa.abs_logNorm_sub_le_three W (by linarith) h1 h2
  rw [abs_le]; constructor
  · by_contra h
    have h := not_le.mp h
    have := abs_le.mp (c1 (by linarith)); unfold logNorm at this h; linarith
  · by_contra h
    have h := not_le.mp h
    have := abs_le.mp (c2 (by linarith)); unfold logNorm at this h; linarith

end MonopoleEquations.EndCoordinateAreaEstimates
