import MonopoleEquations.CuspNeckDensities.ModulusChangeSpecification
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDepth
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem smoothRamp_eq_zero_of_le {a u : ℝ} (h : u ≤ a) : smoothRamp a u = 0 := by
  simp [smoothRamp, Real.smoothTransition.zero_of_nonpos (by linarith : u - a ≤ 0)]

theorem smoothRamp_nonneg {a u : ℝ} (ha : 0 ≤ a) : 0 ≤ smoothRamp a u := by
  rcases le_or_gt u a with h | h
  · rw [smoothRamp_eq_zero_of_le h]
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)

theorem smoothRamp_le_self {a u : ℝ} (hu : 0 ≤ u) : smoothRamp a u ≤ u := by
  unfold smoothRamp
  exact mul_le_of_le_one_right hu (Real.smoothTransition.le_one _)

theorem smoothRamp_eq_self_of_add_one_le {a u : ℝ} (h : a + 1 ≤ u) : smoothRamp a u = u := by
  simp [smoothRamp, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ u - a)]

theorem contDiff_smoothRamp (a : ℝ) : ContDiff ℝ ∞ (smoothRamp a) := by
  unfold smoothRamp
  exact contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem logNorm_conj (w : ℂ) : logNorm (conj w) = logNorm w := by simp [logNorm]

theorem logNorm_inv (w : ℂ) : logNorm w⁻¹ = -logNorm w := by simp [logNorm, Real.log_inv]

theorem triangularEndDepthSum_horizontalNeg_eq (c : ConstantChoice) (w : ℂ) : c.triangularEndDepthSum .horizontalNeg w = smoothRamp c.initialDepth (-2 * logNorm w) + smoothRamp c.initialDepth (2 * logNorm w) := by
  simp [ConstantChoice.triangularEndDepthSum, ConstantChoice.neighbourDepth, endDepth, cornerInTriangle, isVertical, Fin.sum_univ_three]

theorem smoothRamp_neg_add_smoothRamp_eq_abs {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : smoothRamp a (-2 * s) + smoothRamp a (2 * s) = smoothRamp a (2 * |s|) := by
  rcases le_total 0 s with h | h
  · rw [smoothRamp_eq_zero_of_le (by linarith), abs_of_nonneg h]; ring
  · rw [smoothRamp_eq_zero_of_le (a := a) (u := 2 * s) (by linarith), abs_of_nonpos h]; ring_nf

theorem sixty_mul_exp_neg_two_mul_le_one {l : ℝ} (hl : 30 ≤ l) : 60 * Real.exp (-(2 * l)) ≤ 1 := by
  have h1 := Real.add_one_le_exp (2 * l)
  have h2 : Real.exp (-(2 * l)) * Real.exp (2 * l) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-(2 * l))
  nlinarith

theorem three_mul_exp_neg_two_mul_le_exp_neg {l : ℝ} (hl : 30 ≤ l) : 3 * Real.exp (-(2 * l)) ≤ Real.exp (-l) := by
  have h1 := Real.add_one_le_exp l
  have h2 : Real.exp (-(2 * l)) * Real.exp l = Real.exp (-l) := by rw [← Real.exp_add]; ring_nf
  have h3 := Real.exp_pos (-(2 * l))
  nlinarith

theorem norm_le_exp_of_logNorm_le {z : ℂ} {t : ℝ} (h : logNorm z ≤ t) : ‖z‖ ≤ Real.exp t := by
  by_cases hz : z = 0
  · simp [hz, (Real.exp_pos t).le]
  · rw [← Real.exp_log (norm_pos_iff.2 hz)]; exact Real.exp_le_exp.2 h

theorem latticeReduce_eq_sub_of_norm_sub_lt (hA : TwoArtanhHalfProperties) {l : ℝ} (hl : 4 ≤ l) {z : ℂ} {j k : ℤ} (h : ‖z - rectangularLatticePoint l j k‖ < 2) :
    latticeReduce l z = z - rectangularLatticePoint l j k := by
  obtain ⟨h1, h2⟩ := (((hA.abs_re_le_abs_im_le_reduce l hl z).2.2 j k).2.2.2 h)
  unfold latticeReduce; rw [h1, h2]

theorem abs_logNorm_twistCoordOfLog_le_two {l : ℝ} (hPu : LengthIndependentData.PunctureCoordSpec l) (hl : 30 ≤ l) (hA : TwoArtanhHalfProperties) {W : ℂ} (h1 : 1 / 10 ≤ ‖W‖)
    (h2 : ‖W‖ ≤ 1) : |logNorm (twistCoordOfLog l W)| ≤ 2 := by
  refine hPu.abs_logNorm_le_two_of_between W (by linarith) (Or.inr ?_)
  have := (hA.norm_localCoord_exp_bounds W h2).1
  have := sixty_mul_exp_neg_two_mul_le_one hl
  linarith

end MonopoleEquations.CuspDepth
