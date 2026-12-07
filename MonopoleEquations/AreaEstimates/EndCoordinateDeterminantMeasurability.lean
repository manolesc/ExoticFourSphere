import MonopoleEquations.AreaEstimates.SheetAreaEstimate
open scoped ContDiff Topology Real ComplexConjugate ENNReal
open Set Metric Filter MeasureTheory Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.EndCoordinateAreaEstimates
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

lemma det_fderiv_eq_norm_sq_of_hasDerivAt {f : ℂ → ℂ} {z d : ℂ} (h : HasDerivAt f d z) : (fderiv ℝ f z).det = ‖d‖ ^ 2 := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars, Algebra.norm_complex_eq,
    Complex.normSq_eq_norm_sq]

lemma measurable_twistCoordOfLog (l : ℝ) : Measurable (twistCoordOfLog l) := by
  unfold twistCoordOfLog twistCoordinate localCoordAtOne; fun_prop

lemma measurable_ofReal_abs_det_fderiv (f : ℂ → ℂ) : Measurable fun z => ENNReal.ofReal |(fderiv ℝ f z).det| :=
  ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
    (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ f)))

lemma localCoordAtOne_conj (v : ℂ) : localCoordAtOne (conj v) = conj (localCoordAtOne v) := by
  have : conj (2 : ℂ) = 2 := map_ofNat _ 2
  simp [localCoordAtOne, map_div₀, this]

lemma logNorm_conj (v : ℂ) : logNorm (conj v) = logNorm v := by simp [logNorm]

lemma exp_two_mul_logNorm {d : ℂ} (h : d ≠ 0) : Real.exp (2 * logNorm d) = ‖d‖ ^ 2 := by
  unfold logNorm
  have hp : 0 < ‖d‖ := norm_pos_iff.mpr h
  rw [show (2 : ℝ) * Real.log ‖d‖ = Real.log (‖d‖ ^ 2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity)]

lemma twistCoordOfLog_zero (l : ℝ) : twistCoordOfLog l 0 = -1 := by simp [twistCoordOfLog, twistCoordinate, localCoordAtOne]

lemma latticeReduce_eq_self_of_norm_lt_one {l : ℝ} (hl : 10 ≤ l) {W : ℂ} (hW : ‖W‖ < 1) : latticeReduce l W = W := by
  have hre := (abs_le.mp ((Complex.abs_re_le_norm W).trans hW.le))
  have him := (abs_le.mp ((Complex.abs_im_le_norm W).trans hW.le))
  have hp := Real.pi_gt_three
  have h1 : realLatticeIndex l W = 0 := by
    unfold realLatticeIndex; rw [round_eq_zero_iff]; constructor
    · rw [le_div_iff₀ (by linarith)]; nlinarith
    · rw [div_lt_iff₀ (by linarith)]; nlinarith
  have h2 : imagLatticeIndex W = 0 := by
    unfold imagLatticeIndex; rw [round_eq_zero_iff]; constructor
    · rw [le_div_iff₀ (by linarith)]; nlinarith
    · rw [div_lt_iff₀ (by linarith)]; nlinarith
  simp [latticeReduce, h1, h2, rectangularLatticePoint]

lemma triangularEndDepthSum_horizontalNeg (c : ConstantChoice) (w : ℂ) : c.triangularEndDepthSum .horizontalNeg w = c.neighbourDepth .horizontalNeg 0 w + c.neighbourDepth .horizontalNeg 1 w := by
  have e0 : cornerInTriangle .horizontalNeg 0 = true := rfl
  have e1 : cornerInTriangle .horizontalNeg 1 = true := rfl
  have e2 : cornerInTriangle .horizontalNeg 2 = false := rfl
  simp only [ConstantChoice.triangularEndDepthSum, Fin.sum_univ_three, e0, e1, e2, if_true, Bool.false_eq_true, if_false]; ring

end MonopoleEquations.EndCoordinateAreaEstimates
