import MonopoleEquations.CuspNeckDensities.TwistCoordinateOfLogSurjectivity
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.PunctureLocalCoordinates
open MonopoleEquations.SurfaceDegenerationHypotheses

lemma logNorm_eq (z : ℂ) : logNorm z = Real.log ‖z‖ := rfl

lemma norm_scaledLocalCoordExp (l : ℝ) (W : ℂ) : ‖scaledLocalCoordExp l W‖ = Real.exp (2 * l) * ‖localCoordAtOne (exp W)‖ := by
  unfold scaledLocalCoordExp; rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma norm_le_of_norm_scaledLocalCoordExp_le (h : TwoArtanhHalfProperties) (l : ℝ) (hl : 10 < l) {W : ℂ} (hW : ‖W‖ < 3)
    (he : ‖scaledLocalCoordExp l W‖ ≤ 3 / 2) : ‖W‖ ≤ 1 / 10 := by
  have hce : Real.exp (-(2 * l)) * Real.exp (2 * l) = 1 := by rw [← Real.exp_add]; simp
  have hz : ‖localCoordAtOne (exp W)‖ ≤ 3 / 2 * Real.exp (-(2 * l)) := by
    rw [norm_scaledLocalCoordExp] at he
    have := mul_le_mul_of_nonneg_left he (exp_neg_two_mul_pos l).le
    rw [← mul_assoc, hce, one_mul] at this; linarith
  have := exp_neg_two_mul_le_of_ten_lt l hl
  have h1 : ‖localCoordAtOne (exp W)‖ ≤ 1 := by linarith
  have h2 := (h.norm_twoArtanhHalf_bounds _ h1).2
  rw [(h.twoArtanhHalf_localCoord_exp W hW).1] at h2
  linarith

lemma punctureRatio_le_two (l : ℝ) (hl : 10 < l) : punctureRatio l ≤ 2 := by
  have e := punctureRatio_sub_one l hl; have := exp_neg_two_mul_le_of_ten_lt l hl; have hp := exp_neg_two_mul_pos l
  have : Real.exp (-(2 * l)) / (2 - Real.exp (-(2 * l)) / 2) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  linarith

lemma abs_logNorm_twistCoordOfLog_le_two (h : TwoArtanhHalfProperties) (l : ℝ) (hl : 10 < l) (W : ℂ) (hW : ‖W‖ < 2)
    (hc : |W.re| ≤ puncturePos l / 2 ∨ 3 * Real.exp (-(2 * l)) ≤ ‖localCoordAtOne (exp W)‖) : |logNorm (twistCoordOfLog l W)| ≤ 2 := by
  rw [logNorm_eq]
  have hW3 : ‖W‖ < 3 := by linarith
  rcases hc with hc | hc
  · rw [twistCoordOfLog_eq_div l hl W hW3, norm_div]
    have hp := puncturePos_pos_and_le l hl
    have hsq : Real.exp (puncturePos l / 2) ^ 2 = Real.exp (puncturePos l) := by rw [sq, ← Real.exp_add, add_halves]
    have hrr : punctureRatio l = Real.exp (puncturePos l / 2) ^ 2 := by
      rw [hsq, (puncturePos_eq_log_punctureRatio l hl).1, Real.exp_log (punctureRatio_pos l hl)]
    rw [show ((punctureRatio l : ℝ) : ℂ) = ((Real.exp (puncturePos l / 2) ^ 2 : ℝ) : ℂ) by rw [hrr]]
    have t1 : 1 < Real.exp (puncturePos l / 2) := Real.one_lt_exp_iff.2 (by linarith)
    have t2 : Real.exp (puncturePos l / 2) ≤ 2 := by
      have := punctureRatio_le_two l hl; rw [hrr] at this; nlinarith
    have hre := abs_le.1 hc
    have hu1 : 1 ≤ Real.exp (puncturePos l / 2) * ‖exp W‖ := by
      rw [Complex.norm_exp, ← Real.exp_add]; exact Real.one_le_exp (by linarith)
    have hu2 : ‖exp W‖ ≤ Real.exp (puncturePos l / 2) := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.2 hre.2
    obtain ⟨m1, m2⟩ := norm_sub_div_norm_mul_sub_one_bounds t1 t2 hu1 hu2
    exact abs_log_le_two_of_mem_Icc m1 m2
  · have hce : Real.exp (2 * l) * Real.exp (-(2 * l)) = 1 := by rw [← Real.exp_add]; simp
    have hη : 3 ≤ ‖scaledLocalCoordExp l W‖ := by
      rw [norm_scaledLocalCoordExp]; nlinarith [mul_le_mul_of_nonneg_left hc (Real.exp_pos (2 * l)).le]
    rw [twistCoordOfLog_eq]; unfold twistCoordinate; rw [norm_div]
    have a1 := norm_bounds_of_norm_sub_le (show ‖2 * scaledLocalCoordExp l W - 1 - 2 * scaledLocalCoordExp l W‖ ≤ 1 by simp)
    have a2 := norm_bounds_of_norm_sub_le (show ‖2 * scaledLocalCoordExp l W + 1 - 2 * scaledLocalCoordExp l W‖ ≤ 1 by simp)
    have n2 : ‖(2 : ℂ) * scaledLocalCoordExp l W‖ = 2 * ‖scaledLocalCoordExp l W‖ := by rw [norm_mul]; simp
    rw [n2] at a1 a2
    have bp : 0 < ‖2 * scaledLocalCoordExp l W + 1‖ := by linarith [a2.1]
    apply abs_log_le_two_of_mem_Icc
    · rw [le_div_iff₀ bp]; linarith [a1.1, a2.2]
    · rw [div_le_iff₀ bp]; linarith [a1.2, a2.1]

lemma norm_bounds_of_norm_two_mul_sub_one_le {η : ℂ} (h : ‖2 * η - 1‖ ≤ ‖2 * η + 1‖ / 2) :
    ‖η‖ ≤ 3 / 2 ∧ 4 / 3 ≤ ‖2 * η + 1‖ ∧ ‖2 * η + 1‖ ≤ 4 := by
  have t1 : ‖(2 * η + 1) - (2 * η - 1)‖ = 2 := by
    rw [show (2 * η + 1) - (2 * η - 1) = (2 : ℂ) by ring]; simp
  have t2 := norm_sub_le (2 * η + 1) (2 * η - 1)
  have t3 := norm_sub_norm_le (2 * η + 1) (2 * η - 1)
  have htri : ‖(4 : ℂ) * η‖ ≤ ‖2 * η - 1‖ + ‖2 * η + 1‖ := by
    rw [show (4 : ℂ) * η = (2 * η - 1) + (2 * η + 1) by ring]; exact norm_add_le _ _
  have n4 : ‖(4 : ℂ) * η‖ = 4 * ‖η‖ := by rw [norm_mul]; simp
  rw [n4] at htri
  refine ⟨by linarith, by linarith, by linarith⟩

lemma norm_bounds_of_norm_two_mul_add_one_le {η : ℂ} (h : 2 * ‖2 * η + 1‖ ≤ ‖2 * η - 1‖) :
    ‖η‖ ≤ 3 / 2 ∧ 4 / 3 ≤ ‖2 * η - 1‖ ∧ ‖2 * η - 1‖ ≤ 4 := by
  have t1 : ‖(2 * η - 1) - (2 * η + 1)‖ = 2 := by
    rw [show (2 * η - 1) - (2 * η + 1) = (-2 : ℂ) by ring]; simp
  have t2 := norm_sub_le (2 * η - 1) (2 * η + 1)
  have t3 := norm_sub_norm_le (2 * η - 1) (2 * η + 1)
  have htri : ‖(4 : ℂ) * η‖ ≤ ‖2 * η - 1‖ + ‖2 * η + 1‖ := by
    rw [show (4 : ℂ) * η = (2 * η - 1) + (2 * η + 1) by ring]; exact norm_add_le _ _
  have n4 : ‖(4 : ℂ) * η‖ = 4 * ‖η‖ := by rw [norm_mul]; simp
  rw [n4] at htri
  refine ⟨by linarith, by linarith, by linarith⟩

end MonopoleEquations.PunctureLocalCoordinates
