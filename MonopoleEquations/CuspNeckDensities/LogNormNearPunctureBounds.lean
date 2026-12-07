import MonopoleEquations.CuspNeckDensities.LogNormTwistCoordinateBounds
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.PunctureLocalCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses

lemma norm_puncturePos_le (l : ℝ) (hl : 10 < l) : ‖((puncturePos l : ℝ) : ℂ)‖ ≤ 1 / 10 := by
  rw [norm_puncturePos l hl]; linarith [(puncturePos_pos_and_le l hl).2]

lemma abs_logNorm_twistCoordOfLog_sub_logNorm_sub_le (h : TwoArtanhHalfProperties) (l : ℝ) (hl : 10 < l) (W : ℂ) (hW : ‖W‖ < 2) (hp : W ≠ ((puncturePos l : ℝ) : ℂ))
    (hv : logNorm (twistCoordOfLog l W) ≤ -1) : |logNorm (twistCoordOfLog l W) - (logNorm (W - ((puncturePos l : ℝ) : ℂ)) + 2 * l)| ≤ 3 := by
  have hW3 : ‖W‖ < 3 := by linarith
  rw [logNorm_eq, logNorm_eq]; rw [logNorm_eq] at hv
  have hv0 : 0 < ‖twistCoordOfLog l W‖ := by
    rcases (norm_nonneg (twistCoordOfLog l W)).lt_or_eq with e | e
    · exact e
    · rw [← e, Real.log_zero] at hv; norm_num at hv
  have hv1 : ‖twistCoordOfLog l W‖ ≤ 1 / 2 := by
    have := (Real.log_le_iff_le_exp hv0).1 hv
    have e1 : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, one_div]; have := Real.add_one_le_exp 1
      exact inv_anti₀ (by norm_num) (by linarith)
    linarith
  rw [twistCoordOfLog_eq] at hv0 hv1 ⊢
  unfold twistCoordinate at hv0 hv1 ⊢
  rw [norm_div] at hv0 hv1 ⊢
  have hb : 0 < ‖2 * scaledLocalCoordExp l W + 1‖ := by
    rcases (norm_nonneg (2 * scaledLocalCoordExp l W + 1)).lt_or_eq with e | e
    · exact e
    · rw [← e, div_zero] at hv0; exact absurd hv0 (lt_irrefl 0)
  have ha0 : 0 < ‖2 * scaledLocalCoordExp l W - 1‖ := by
    rcases (norm_nonneg (2 * scaledLocalCoordExp l W - 1)).lt_or_eq with e | e
    · exact e
    · rw [← e, zero_div] at hv0; exact absurd hv0 (lt_irrefl 0)
  have hab : ‖2 * scaledLocalCoordExp l W - 1‖ ≤ ‖2 * scaledLocalCoordExp l W + 1‖ / 2 := by
    rw [div_le_iff₀ hb] at hv1; linarith
  obtain ⟨e1, e2, e3⟩ := norm_bounds_of_norm_two_mul_sub_one_le hab
  have hWs : ‖W‖ ≤ 1 / 10 := norm_le_of_norm_scaledLocalCoordExp_le h l hl hW3 e1
  obtain ⟨f1, f2⟩ := norm_localCoordAtOne_exp_sub_bounds hWs (norm_puncturePos_le l hl)
  have ha : ‖2 * scaledLocalCoordExp l W - 1‖ =
      2 * Real.exp (2 * l) * ‖localCoordAtOne (exp W) - localCoordAtOne (exp ((puncturePos l : ℝ) : ℂ))‖ := by
    rw [two_mul_scaledLocalCoordExp_sub_one h l hl, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; norm_num
  have hn : 0 < ‖W - ((puncturePos l : ℝ) : ℂ)‖ := norm_pos_iff.2 (sub_ne_zero.2 hp)
  have hC := Real.exp_pos (2 * l)
  have key : Real.log (‖2 * scaledLocalCoordExp l W - 1‖ / ‖2 * scaledLocalCoordExp l W + 1‖) -
      (Real.log ‖W - ((puncturePos l : ℝ) : ℂ)‖ + 2 * l) =
      Real.log (2 * ‖localCoordAtOne (exp W) - localCoordAtOne (exp ((puncturePos l : ℝ) : ℂ))‖ /
        (‖W - ((puncturePos l : ℝ) : ℂ)‖ * ‖2 * scaledLocalCoordExp l W + 1‖)) := by
    have e2l : 2 * l = Real.log (Real.exp (2 * l)) := (Real.log_exp _).symm
    rw [e2l, ← Real.log_mul hn.ne' hC.ne', ← Real.log_div (div_pos ha0 hb).ne' (mul_pos hn hC).ne']
    congr 1; rw [ha]; field_simp
  rw [key]
  have nB := mul_pos hn hb
  have k1 := mul_le_mul_of_nonneg_left e3 hn.le
  have k2 := mul_le_mul_of_nonneg_left e2 hn.le
  refine (abs_log_le_two_of_mem_Icc ?_ ?_).trans (by norm_num)
  · rw [le_div_iff₀ nB]; linarith
  · rw [div_le_iff₀ nB]; linarith

lemma abs_logNorm_twistCoordOfLog_add_logNorm_add_le (h : TwoArtanhHalfProperties) (l : ℝ) (hl : 10 < l) (W : ℂ) (hW : ‖W‖ < 2) (hm : W ≠ -((puncturePos l : ℝ) : ℂ))
    (hv : 1 ≤ logNorm (twistCoordOfLog l W)) : |logNorm (twistCoordOfLog l W) + (logNorm (W + ((puncturePos l : ℝ) : ℂ)) + 2 * l)| ≤ 3 := by
  have hW3 : ‖W‖ < 3 := by linarith
  rw [logNorm_eq, logNorm_eq]; rw [logNorm_eq] at hv
  have hv0 : 0 < ‖twistCoordOfLog l W‖ := by
    rcases (norm_nonneg (twistCoordOfLog l W)).lt_or_eq with e | e
    · exact e
    · rw [← e, Real.log_zero] at hv; norm_num at hv
  have hv1 : 2 ≤ ‖twistCoordOfLog l W‖ := by
    have := (Real.le_log_iff_exp_le hv0).1 hv
    have := Real.add_one_le_exp 1
    linarith
  rw [twistCoordOfLog_eq] at hv0 hv1 ⊢
  unfold twistCoordinate at hv0 hv1 ⊢
  rw [norm_div] at hv0 hv1 ⊢
  have hb : 0 < ‖2 * scaledLocalCoordExp l W + 1‖ := by
    rcases (norm_nonneg (2 * scaledLocalCoordExp l W + 1)).lt_or_eq with e | e
    · exact e
    · rw [← e, div_zero] at hv0; exact absurd hv0 (lt_irrefl 0)
  have ha0 : 0 < ‖2 * scaledLocalCoordExp l W - 1‖ := by
    rcases (norm_nonneg (2 * scaledLocalCoordExp l W - 1)).lt_or_eq with e | e
    · exact e
    · rw [← e, zero_div] at hv0; exact absurd hv0 (lt_irrefl 0)
  have hab : 2 * ‖2 * scaledLocalCoordExp l W + 1‖ ≤ ‖2 * scaledLocalCoordExp l W - 1‖ := by
    rw [le_div_iff₀ hb] at hv1; linarith
  obtain ⟨e1, e2, e3⟩ := norm_bounds_of_norm_two_mul_add_one_le hab
  have hWs : ‖W‖ ≤ 1 / 10 := norm_le_of_norm_scaledLocalCoordExp_le h l hl hW3 e1
  have hq : ‖-((puncturePos l : ℝ) : ℂ)‖ ≤ 1 / 10 := by rw [norm_neg]; exact norm_puncturePos_le l hl
  obtain ⟨f1, f2⟩ := norm_localCoordAtOne_exp_sub_bounds hWs hq
  rw [sub_neg_eq_add] at f1 f2
  have hbn : ‖2 * scaledLocalCoordExp l W + 1‖ =
      2 * Real.exp (2 * l) * ‖localCoordAtOne (exp W) - localCoordAtOne (exp (-((puncturePos l : ℝ) : ℂ)))‖ := by
    rw [two_mul_scaledLocalCoordExp_add_one h l hl, norm_mul, norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; norm_num
  have hn : 0 < ‖W + ((puncturePos l : ℝ) : ℂ)‖ := by
    apply norm_pos_iff.2; intro e; apply hm; linear_combination e
  have hC := Real.exp_pos (2 * l)
  have hd : 0 < ‖localCoordAtOne (exp W) - localCoordAtOne (exp (-((puncturePos l : ℝ) : ℂ)))‖ := by linarith
  have key : Real.log (‖2 * scaledLocalCoordExp l W - 1‖ / ‖2 * scaledLocalCoordExp l W + 1‖) +
      (Real.log ‖W + ((puncturePos l : ℝ) : ℂ)‖ + 2 * l) =
      Real.log (‖2 * scaledLocalCoordExp l W - 1‖ * ‖W + ((puncturePos l : ℝ) : ℂ)‖ /
        (2 * ‖localCoordAtOne (exp W) - localCoordAtOne (exp (-((puncturePos l : ℝ) : ℂ)))‖)) := by
    have e2l : 2 * l = Real.log (Real.exp (2 * l)) := (Real.log_exp _).symm
    rw [e2l, ← Real.log_mul hn.ne' hC.ne', ← Real.log_mul (div_pos ha0 hb).ne' (mul_pos hn hC).ne']
    congr 1; rw [hbn]; field_simp
  rw [key]
  have nB : 0 < 2 * ‖localCoordAtOne (exp W) - localCoordAtOne (exp (-((puncturePos l : ℝ) : ℂ)))‖ := by linarith
  have k1 := mul_le_mul_of_nonneg_right e3 hn.le
  have k2 := mul_le_mul_of_nonneg_right e2 hn.le
  refine (abs_log_le_two_of_mem_Icc ?_ ?_).trans (by norm_num)
  · rw [le_div_iff₀ nB]; linarith
  · rw [div_le_iff₀ nB]; linarith

end MonopoleEquations.PunctureLocalCoordinates
