import MonopoleEquations.CuspNeckDensities.CuspDepthSmoothRamp
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDepth
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

variable {P : LengthIndependentData} (hA : TwoArtanhHalfProperties) (hPu : LengthIndependentData.PunctureCoordSpec P.baseModulus) (hl : 30 ≤ P.baseModulus) (hs : 20 ≤ P.constants.initialDepth)
include hA hPu hl hs

theorem cuspDepth_eq_smoothRamp_of_norm_latticeReduce_lt {x : ℂ} (hx : ‖latticeReduce P.baseModulus x‖ < 1) :
    P.cuspDepthOfData x = smoothRamp P.constants.initialDepth (2 * |logNorm (twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus x))|) := by
  unfold LengthIndependentData.cuspDepthOfData cuspDepth
  split_ifs with h
  · rw [triangularEndDepthSum_horizontalNeg_eq, logNorm_conj, smoothRamp_neg_add_smoothRamp_eq_abs (by linarith)]
  · have := abs_logNorm_twistCoordOfLog_le_two hPu hl hA (W := latticeReduce P.baseModulus x) (by linarith [not_lt.1 h]) hx.le
    rw [smoothRamp_eq_zero_of_le]; linarith

theorem cuspDepth_eq_zero_of_le_norm_latticeReduce {x : ℂ} (hx : 1 / 10 ≤ ‖latticeReduce P.baseModulus x‖) : P.cuspDepthOfData x = 0 := by
  unfold LengthIndependentData.cuspDepthOfData cuspDepth
  split_ifs with h
  · rw [triangularEndDepthSum_horizontalNeg_eq, logNorm_conj, smoothRamp_neg_add_smoothRamp_eq_abs (by linarith)]
    have := abs_logNorm_twistCoordOfLog_le_two hPu hl hA hx (by linarith)
    exact smoothRamp_eq_zero_of_le (by linarith)
  · rfl

omit hPu in
theorem cuspDepth_nonneg (x : ℂ) : 0 ≤ P.cuspDepthOfData x := by
  unfold LengthIndependentData.cuspDepthOfData cuspDepth
  split_ifs
  · rw [triangularEndDepthSum_horizontalNeg_eq]; exact add_nonneg (smoothRamp_nonneg (by linarith)) (smoothRamp_nonneg (by linarith))
  · exact le_rfl

omit hPu hs in
theorem cuspDepth_add_latticePoint (x : ℂ) (j k : ℤ) : P.cuspDepthOfData (x + rectangularLatticePoint P.baseModulus j k) = P.cuspDepthOfData x := by
  unfold LengthIndependentData.cuspDepthOfData cuspDepth
  rw [((hA.abs_re_le_abs_im_le_reduce P.baseModulus (by linarith) x).2.2 j k).2.2.1]

theorem cuspDepth_eq_triangularEndDepthSum_of_norm_sub_lt (x : ℂ) (j k : ℤ) (hx : ‖x - rectangularLatticePoint P.baseModulus j k‖ < 1) :
    P.cuspDepthOfData x = P.constants.triangularEndDepthSum .horizontalNeg (conj (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k))) := by
  have hr : latticeReduce P.baseModulus x = x - rectangularLatticePoint P.baseModulus j k := latticeReduce_eq_sub_of_norm_sub_lt hA (by linarith) (by linarith)
  rw [cuspDepth_eq_smoothRamp_of_norm_latticeReduce_lt hA hPu hl hs (hr ▸ hx), hr, triangularEndDepthSum_horizontalNeg_eq, logNorm_conj, smoothRamp_neg_add_smoothRamp_eq_abs (by linarith)]

theorem cuspDepth_le_and_eq_of_norm_latticeReduce_lt (x : ℂ) (hx : ‖latticeReduce P.baseModulus x‖ < 1) :
    P.cuspDepthOfData x ≤ 2 * |logNorm (twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus x))| ∧
    (P.constants.initialDepth + 1 ≤ 2 * |logNorm (twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus x))| ∨ P.constants.initialDepth + 1 ≤ P.cuspDepthOfData x →
      P.cuspDepthOfData x = 2 * |logNorm (twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus x))|) := by
  rw [cuspDepth_eq_smoothRamp_of_norm_latticeReduce_lt hA hPu hl hs hx]
  have h0 : 0 ≤ 2 * |logNorm (twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus x))| := by positivity
  refine ⟨smoothRamp_le_self h0, ?_⟩
  rintro (h | h)
  · exact smoothRamp_eq_self_of_add_one_le h
  · exact smoothRamp_eq_self_of_add_one_le (h.trans (smoothRamp_le_self h0))

theorem latticeReduce_bounds_of_cuspDepth_ne_zero (x : ℂ) (hx : x ∈ offPunctures P.baseModulus) (hne : P.cuspDepthOfData x ≠ 0) :
    ‖latticeReduce P.baseModulus x‖ ≤ 3 * Real.exp (-(2 * P.baseModulus)) ∧ OnBubbleSide P.baseModulus x ∧
      P.constants.initialDepth / 2 < |logNorm (twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus x))| := by
  have h1 : ‖latticeReduce P.baseModulus x‖ < 1 / 2 := by
    by_contra h; apply hne; unfold LengthIndependentData.cuspDepthOfData cuspDepth; rw [if_neg h]
  set W := latticeReduce P.baseModulus x with hWdef
  have hbe := cuspDepth_eq_smoothRamp_of_norm_latticeReduce_lt hA hPu hl hs (x := x) (by linarith)
  have hbig : P.constants.initialDepth < 2 * |logNorm (twistCoordOfLog P.baseModulus W)| := by
    by_contra h; apply hne; rw [hbe, smoothRamp_eq_zero_of_le (not_lt.1 h)]
  have hXX : ‖localCoordAtOne (exp W)‖ < 3 * Real.exp (-(2 * P.baseModulus)) := by
    by_contra h
    have := hPu.abs_logNorm_le_two_of_between W (by linarith) (Or.inr (not_lt.1 h))
    linarith
  have hp := hPu.puncturePos_bounds
  have hp0 : 0 ≤ puncturePos P.baseModulus := le_trans (by positivity) hp.1
  have hpn : ‖(puncturePos P.baseModulus : ℂ)‖ = puncturePos P.baseModulus := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp0]
  have he := Real.exp_pos (-(2 * P.baseModulus))
  refine ⟨?_, ⟨h1, hXX.trans_le (three_mul_exp_neg_two_mul_le_exp_neg hl)⟩, by linarith⟩
  have hc := hPu.abs_logNorm_sub_le_three W (by linarith) hx.1 hx.2
  rcases _root_.lt_abs.1 (show P.constants.initialDepth / 2 < |logNorm (twistCoordOfLog P.baseModulus W)| by linarith) with h | h
  · have h2 := (abs_le.1 (hc.2 (by linarith))).2
    have h3 : ‖W + puncturePos P.baseModulus‖ ≤ Real.exp (-(2 * P.baseModulus)) := norm_le_exp_of_logNorm_le (by linarith)
    calc ‖W‖ = ‖(W + puncturePos P.baseModulus) - puncturePos P.baseModulus‖ := by ring_nf
      _ ≤ ‖W + puncturePos P.baseModulus‖ + ‖(puncturePos P.baseModulus : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by rw [hpn]; linarith
  · have h2 := (abs_le.1 (hc.1 (by linarith))).1
    have h3 : ‖W - puncturePos P.baseModulus‖ ≤ Real.exp (-(2 * P.baseModulus)) := norm_le_exp_of_logNorm_le (by linarith)
    calc ‖W‖ = ‖(W - puncturePos P.baseModulus) + puncturePos P.baseModulus‖ := by ring_nf
      _ ≤ ‖W - puncturePos P.baseModulus‖ + ‖(puncturePos P.baseModulus : ℂ)‖ := norm_add_le _ _
      _ ≤ _ := by rw [hpn]; linarith

end MonopoleEquations.CuspDepth
