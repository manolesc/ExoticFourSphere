import MonopoleEquations.AreaEstimates.EndCoordinateFormulas
open scoped ContDiff Topology Real ComplexConjugate ENNReal
open Set Metric Filter MeasureTheory Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.EndCoordinateAreaEstimates
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

def logScale (R δ : ℝ) : ℝ := R + 1 + 2 * Real.exp R - Real.log δ
def halfExpNeg (s : ℝ) : ℝ := Real.exp (-(s + 1)) / 2
def areaConstant (R s : ℝ) : ℝ := 4 * expBoundConstant R (halfExpNeg s) + 6 * logScale R (halfExpNeg s)

lemma halfExpNeg_pos (s : ℝ) : 0 < halfExpNeg s := by unfold halfExpNeg; positivity
lemma halfExpNeg_le_one {s : ℝ} (hs : 0 ≤ s) : halfExpNeg s ≤ 1 := by
  unfold halfExpNeg
  have : Real.exp (-(s + 1)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith
lemma log_halfExpNeg_nonpos {s : ℝ} (hs : 0 ≤ s) : Real.log (halfExpNeg s) ≤ 0 := Real.log_nonpos (halfExpNeg_pos s).le (halfExpNeg_le_one hs)

lemma logScale_halfExpNeg_nonneg {R s : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) : 0 ≤ logScale R (halfExpNeg s) := by
  unfold logScale; have := log_halfExpNeg_nonpos hs; have := Real.exp_pos R; linarith

lemma expBoundConstant_halfExpNeg_nonneg {R s : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) : 0 ≤ expBoundConstant R (halfExpNeg s) := by
  unfold expBoundConstant; have := log_halfExpNeg_nonpos hs; have := Real.exp_pos R
  have : 0 ≤ (1 + Real.exp R ^ 2 + (Real.exp R + 1) ^ 2) / 2 := by positivity
  linarith

lemma abs_logNorm_logDeriv_endCoordinate_zero_le {D : TubeFace} (hD : isVertical D = false) {w : ℂ} {R δ : ℝ} (hR : |logNorm w| ≤ R) (hδ : Real.log δ ≤ 0) :
    |logNorm (deriv (endCoordinate D 0) w / endCoordinate D 0 w)| ≤ logScale R δ := by
  rw [logNorm_logDeriv_endCoordinate_zero hD, abs_neg]; unfold logScale; linarith [Real.exp_pos R]

lemma abs_logNorm_logDeriv_endCoordinate_one_le {D : TubeFace} (hD : isVertical D = false) {w : ℂ} {R δ : ℝ} (hw : w ≠ 0) (hR : |logNorm w| ≤ R)
    (hδ : Real.log δ ≤ 0) : |logNorm (deriv (endCoordinate D 1) w / endCoordinate D 1 w)| ≤ logScale R δ := by
  rw [logNorm_logDeriv_endCoordinate_one hD hw, abs_neg]; unfold logScale; linarith [Real.exp_pos R]

lemma abs_logNorm_logDeriv_endCoordinate_two_le {c : ConstantChoice} {D : TubeFace} (hD : isVertical D = false) (hs1 : 0 ≤ c.initialDepth) (hs3 : 2 ≤ c.terminalDepth) {w : ℂ} {R : ℝ}
    (hw : w ≠ 0) (hR : |logNorm w| ≤ R) (h1 : halfExpNeg c.terminalDepth ≤ ‖w - 1‖) (hj : c.terminalDepth < c.neighbourDepth D 2 w) :
    |logNorm (deriv (endCoordinate D 2) w / endCoordinate D 2 w)| ≤ logScale R (halfExpNeg c.terminalDepth) := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans hR
  simp only [ConstantChoice.neighbourDepth] at hj
  have h := lt_of_lt_smoothRamp hs1 (by linarith) hj
  rw [endDepth_two_eq_neg_logNorm_localCoordAtOne hD] at h
  obtain ⟨a, b, e⟩ := ne_one_and_one_le_norm_add_one_of_lt_neg_logNorm hs3 h
  rw [logNorm_logDeriv_endCoordinate_two hD a b]
  have e1 := abs_le.mp (abs_log_norm_add_one_le hw hR e)
  have e2 := abs_le.mp (abs_log_norm_sub_one_le hw hR (halfExpNeg_pos _) (halfExpNeg_le_one (by linarith)) h1)
  have l2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have l2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold logScale
  rw [abs_le]; constructor <;> linarith

lemma neg_smoothStep_mul_pantsEndLogDensity_le {c : ConstantChoice} {D : TubeFace} {j : Fin 3} {w : ℂ} {U Λ : ℝ} (hU : |pantsLogDensity w| ≤ U) (hU0 : 0 ≤ U)
    (hΛ0 : 0 ≤ Λ) (hr : c.terminalDepth < c.neighbourDepth D j w → |logNorm (deriv (endCoordinate D j) w / endCoordinate D j w)| ≤ Λ) :
    -(smoothStep (c.neighbourDepth D j w - c.terminalDepth) * pantsEndLogDensity D j w) ≤ U + 2 * Λ := by
  rcases le_or_gt (c.neighbourDepth D j w - c.terminalDepth) 0 with h | h
  · have : smoothStep (c.neighbourDepth D j w - c.terminalDepth) = 0 := Real.smoothTransition.zero_of_nonpos h
    rw [this]; linarith
  · have h2 := abs_le.mp (hr (by linarith))
    have hs0 := Real.smoothTransition.nonneg (c.neighbourDepth D j w - c.terminalDepth)
    have hs1 := Real.smoothTransition.le_one (c.neighbourDepth D j w - c.terminalDepth)
    have hU' := abs_le.mp hU
    have hrP : -(U + 2 * Λ) ≤ pantsEndLogDensity D j w := by unfold pantsEndLogDensity; linarith
    nlinarith

lemma profileRemainder_le_areaConstant {c : ConstantChoice} {D : TubeFace} (hD : isVertical D = false) (hs1 : 0 ≤ c.initialDepth) (hs3 : 2 ≤ c.terminalDepth) {w : ℂ} {R : ℝ}
    (hw : w ≠ 0) (hR : |logNorm w| ≤ R) (h1 : halfExpNeg c.terminalDepth ≤ ‖w - 1‖) : profileRemainder c D w ≤ areaConstant R c.terminalDepth := by
  have hR0 : 0 ≤ R := (abs_nonneg _).trans hR
  have hs : 0 ≤ c.terminalDepth := by linarith
  have hU := abs_pantsLogDensity_le hw hR (halfExpNeg_pos _) (halfExpNeg_le_one hs) h1
  have hU0 := expBoundConstant_halfExpNeg_nonneg hR0 hs
  have hΛ0 := logScale_halfExpNeg_nonneg hR0 hs
  have hδ := log_halfExpNeg_nonpos hs
  have t0 := neg_smoothStep_mul_pantsEndLogDensity_le (c := c) (D := D) (j := 0) hU hU0 hΛ0 (fun _ => abs_logNorm_logDeriv_endCoordinate_zero_le hD hR hδ)
  have t1 := neg_smoothStep_mul_pantsEndLogDensity_le (c := c) (D := D) (j := 1) hU hU0 hΛ0 (fun _ => abs_logNorm_logDeriv_endCoordinate_one_le hD hw hR hδ)
  have t2 := neg_smoothStep_mul_pantsEndLogDensity_le (c := c) (D := D) (j := 2) hU hU0 hΛ0 (abs_logNorm_logDeriv_endCoordinate_two_le hD hs1 hs3 hw hR h1)
  have hU' := (abs_le.mp hU).2
  simp only [profileRemainder, Fin.sum_univ_three]
  unfold areaConstant; linarith

end MonopoleEquations.EndCoordinateAreaEstimates
