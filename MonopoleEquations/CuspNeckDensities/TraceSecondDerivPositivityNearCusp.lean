import MonopoleEquations.CuspNeckDensities.TraceSecondDerivPositivityOnNeck
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.InitialDensityTraceSecondDeriv
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

lemma latticeReduce_eq_self_of_norm_lt_two (hAth : TwoArtanhHalfProperties) {l : ℝ} (hl : 4 ≤ l) {y : ℂ} (hy : ‖y‖ < 2) : latticeReduce l y = y := by
  have h0 : rectangularLatticePoint l 0 0 = 0 := by simp [rectangularLatticePoint]
  obtain ⟨hj, hk⟩ := ((hAth.abs_re_le_abs_im_le_reduce l hl y).2.2 0 0).2.2.2 (by rw [h0, sub_zero]; exact hy)
  simp [latticeReduce, hj, hk, h0]

lemma triangularEndDepthSum_horizontalNeg (c : ConstantChoice) (w : ℂ) : c.triangularEndDepthSum .horizontalNeg w = smoothRamp c.initialDepth (-2 * logNorm w) + smoothRamp c.initialDepth (2 * logNorm w) := by
  simp [ConstantChoice.triangularEndDepthSum, cornerInTriangle, Fin.sum_univ_three, ConstantChoice.neighbourDepth, endDepth, isVertical]
lemma logNorm_conj (w : ℂ) : logNorm (conj w) = logNorm w := by simp [logNorm]

lemma triangularEndDepthSum_horizontalNeg_conj_of_le (c : ConstantChoice) (hs1 : 0 ≤ c.initialDepth) {a : ℝ} (ha : a = 2 ∨ a = -2) {w : ℂ} (h : c.initialDepth + 1 ≤ a * logNorm w) :
    c.triangularEndDepthSum .horizontalNeg (conj w) = a * logNorm w := by
  rw [triangularEndDepthSum_horizontalNeg, logNorm_conj]
  rcases ha with rfl | rfl
  · rw [smoothRamp_eq_zero_of_le (by linarith), smoothRamp_eq_self_of_add_one_le h, zero_add]
  · rw [smoothRamp_eq_self_of_add_one_le (by linarith), smoothRamp_eq_zero_of_le (by linarith), add_zero]

lemma contDiff_conj : ContDiff ℝ ∞ (fun w : ℂ => conj w) := by
  exact Complex.conjCLE.contDiff

variable [hP : Fact ProfileFunctionProperties] [hL : Fact TraceSecondDerivRules]

section
variable (P : LengthIndependentData) (hU : P.InitialDensityProperties)
include hU

lemma traceSecondDeriv_initialDensity_pos_near_cusp (hAth : TwoArtanhHalfProperties) {l t : ℝ} (hPun : LengthIndependentData.PunctureCoordSpec l) (hl4 : 4 ≤ l) (hl : P.baseModulus / 2 < l)
    (hA : 0 < P.constants.lengthOffset) (hs1 : 0 ≤ P.constants.initialDepth) (hs13 : P.constants.initialDepth ≤ P.constants.terminalDepth) (ht : 0 ≤ t) {W : ℂ} (hW : ‖W‖ < 1 / 2)
    (hS : W ∈ offPunctures l) {a : ℝ} (ha : a = 2 ∨ a = -2) (hc : P.constants.terminalDepth + 1 < a * logNorm (twistCoordOfLog l W))
    (htb : t * (P.constants.lengthOffset + cuspDepth P.constants l W) < 1) : 0 < traceSecondDeriv (initialDensity P.constants l t) W := by
  have hr : ∀ y : ℂ, ‖y‖ < 2 → latticeReduce l y = y := fun y hy => latticeReduce_eq_self_of_norm_lt_two hAth hl4 hy
  have hWr := hr W (by linarith)
  have hSW : W ≠ puncturePos l ∧ W ≠ -puncturePos l := by simpa [offPunctures, hWr] using hS
  obtain ⟨han, hd, -, hz, -⟩ := hPun.analyticAt_twistCoordOfLog W (by linarith) hSW.2
  have hv0 : twistCoordOfLog l W ≠ 0 := fun h => hSW.1 (hz.1 h)
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> norm_num
  have hcg : ContinuousAt (fun y => a * logNorm (twistCoordOfLog l y)) W :=
    (contDiffAt_of_isSmoothNear (isSmoothNear_mul (isSmoothNear_const a W) (isSmoothNear_logNorm_comp (isSmoothNear_of_analyticAt han) hv0))).continuousAt
  have hbe : ∀ y : ℂ, ‖y‖ < 1 / 2 → P.constants.terminalDepth + 1 < a * logNorm (twistCoordOfLog l y) → cuspDepth P.constants l y = a * logNorm (twistCoordOfLog l y) := by
    intro y hy hy2
    unfold cuspDepth; rw [hr y (by linarith), if_pos hy]
    exact triangularEndDepthSum_horizontalNeg_conj_of_le P.constants hs1 ha (by linarith)
  have he : initialDensity P.constants l t =ᶠ[𝓝 W] fun y => selfInteractionTerm P.constants.lengthOffset t (a * logNorm (twistCoordOfLog l y)) + 2 * logNorm (deriv (twistCoordOfLog l) y / twistCoordOfLog l y) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hW), hPun.isOpen_offPunctures_and_invariant.1.mem_nhds hS,
      hcg.eventually (lt_mem_nhds hc)] with y hy hyS hy2
    have hy' : ‖y‖ < 1 / 2 := mem_ball_zero_iff.1 hy
    rw [hU.initialDensity_eq_cuspDensity_of_deep l t hl y hyS (by rw [hbe y hy' hy2]; exact hy2.le), hr y (by linarith)]
    unfold cuspDensity
    rw [triangularEndDepthSum_horizontalNeg_conj_of_le P.constants hs1 ha (by linarith)]
  rw [traceSecondDeriv_congr he]
  obtain ⟨a1, b1, c1⟩ := harmonic_gradNormSq_pos_const_mul_logNorm_comp han hv0 hd ha0
  have hx : 0 < P.constants.lengthOffset + a * logNorm (twistCoordOfLog l W) := by linarith
  have hx' : t * (P.constants.lengthOffset + a * logNorm (twistCoordOfLog l W)) < 1 := by rwa [← hbe W hW hc]
  obtain ⟨s1, p1, -, -⟩ := traceSecondDeriv_selfInteractionTerm_comp_pos a1 b1 c1 hA ht hx hx'
  obtain ⟨s2, l2⟩ := isSmoothNear_and_traceSecondDeriv_logNorm_eq_zero (h := fun y => deriv (twistCoordOfLog l) y / twistCoordOfLog l y) (han.deriv.div han hv0) (div_ne_zero hd hv0)
  rw [(hL.out.traceSecondDeriv_add_sub s1 s2).1, l2, add_zero]; exact p1

lemma traceSecondDeriv_initialDensity_pos_near_bubble (hAth : TwoArtanhHalfProperties) {l t : ℝ} (hPun : LengthIndependentData.PunctureCoordSpec l) (hl4 : 4 ≤ l) (hl : P.baseModulus / 2 < l) {W : ℂ}
    (hW : ‖W‖ < 1) (hS : W ∈ offPunctures l) (hz : ‖localCoordAtOne (exp W)‖ < Real.exp (-(4 / 5 * l)))
    (hK : IsSmoothNear (fun y => faceBaseDensity P.constants .horizontalNeg ((t, scaleOfModulus P.constants l), y)) (conj (twistCoordOfLog l W)) ∧
      0 < traceSecondDeriv (fun y => faceBaseDensity P.constants .horizontalNeg ((t, scaleOfModulus P.constants l), y)) (conj (twistCoordOfLog l W))) : 0 < traceSecondDeriv (initialDensity P.constants l t) W := by
  have hr : ∀ y : ℂ, ‖y‖ < 2 → latticeReduce l y = y := fun y hy => latticeReduce_eq_self_of_norm_lt_two hAth hl4 hy
  have hSy : ∀ y : ℂ, ‖y‖ < 1 → y ∈ offPunctures l → y ≠ puncturePos l ∧ y ≠ -puncturePos l := by
    intro y hy hyS; simpa [offPunctures, hr y (by linarith)] using hyS
  obtain ⟨han, hd, -, hz0, -⟩ := hPun.analyticAt_twistCoordOfLog W (by linarith) (hSy W hW hS).2
  have hcz : ContinuousAt (fun y => ‖localCoordAtOne (exp y)‖) W :=
    ((hAth.twoArtanhHalf_localCoord_exp W (by linarith)).2.1.continuousAt).norm
  have he : initialDensity P.constants l t =ᶠ[𝓝 W] fun y => (fun w => faceBaseDensity P.constants .horizontalNeg ((t, scaleOfModulus P.constants l), conj w)) (twistCoordOfLog l y) +
      2 * logNorm (deriv (twistCoordOfLog l) y) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hW), hPun.isOpen_offPunctures_and_invariant.1.mem_nhds hS,
      hcz.eventually (gt_mem_nhds hz)] with y hy hyS hyz
    have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
    show initialDensity P.constants l t y = basePotentialNeck P.constants t (scaleOfModulus P.constants l) (conj (twistCoordOfLog l y)) + 2 * logNorm (deriv (twistCoordOfLog l) y)
    by_cases hy0 : y = 0
    · subst hy0
      refine hU.initialDensity_eq_basePotentialNeck_of_near_zero l t hl 0 hyS hy1 ?_ (Or.inr rfl)
      have : logNorm (localCoordAtOne (twistCoordOfLog l 0)) = 0 := by simp [twistCoordOfLog, twistCoordinate, localCoordAtOne, logNorm]
      rw [this]; linarith
    · obtain ⟨-, -, -, -, hprod⟩ := hPun.analyticAt_twistCoordOfLog y (by linarith) (hSy y hy1 hyS).2
      have hp := hprod hy0
      have hnz : localCoordAtOne (exp y) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hp
        have : (Real.exp (-(2 * l)) : ℂ) = 0 := by linear_combination hp
        exact (Real.exp_pos _).ne' (by exact_mod_cast this)
      have hnv : localCoordAtOne (twistCoordOfLog l y) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hp
        have : (Real.exp (-(2 * l)) : ℂ) = 0 := by linear_combination hp
        exact (Real.exp_pos _).ne' (by exact_mod_cast this)
      have hsum : logNorm (localCoordAtOne (twistCoordOfLog l y)) + logNorm (localCoordAtOne (exp y)) = -(2 * l) := by
        unfold logNorm
        rw [← Real.log_mul (norm_ne_zero_iff.2 hnv) (norm_ne_zero_iff.2 hnz), ← norm_mul, hp, norm_neg,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp]
      have hlz : logNorm (localCoordAtOne (exp y)) < -(4 / 5 * l) := by
        unfold logNorm
        rw [← Real.log_exp (-(4 / 5 * l))]
        exact Real.log_lt_log (norm_pos_iff.2 hnz) hyz
      have h65 : -(6 / 5 * l) < logNorm (localCoordAtOne (twistCoordOfLog l y)) := by linarith
      exact hU.initialDensity_eq_basePotentialNeck_of_near_zero l t hl y hyS hy1 (by linarith) (hU.lt_neg_logNorm_or_eq_zero_of_near_zero l hl y hyS hy1 h65)
  rw [traceSecondDeriv_congr he]
  have sg : IsSmoothNear (fun w => faceBaseDensity P.constants .horizontalNeg ((t, scaleOfModulus P.constants l), conj w)) (twistCoordOfLog l W) :=
    isSmoothNear_comp (f := fun w : ℂ => conj w) (g := fun y => faceBaseDensity P.constants .horizontalNeg ((t, scaleOfModulus P.constants l), y)) hK.1 (isSmoothNear_of_contDiff contDiff_conj _)
  have s1 := isSmoothNear_comp sg (isSmoothNear_of_analyticAt han)
  obtain ⟨s2, l2⟩ := isSmoothNear_and_traceSecondDeriv_logNorm_eq_zero han.deriv hd
  rw [(hL.out.traceSecondDeriv_add_sub s1 s2).1, l2, add_zero, (hL.out.traceSecondDeriv_comp_analyticAt han sg).1,
    (hL.out.traceSecondDeriv_comp_conj (fun y => faceBaseDensity P.constants .horizontalNeg ((t, scaleOfModulus P.constants l), y)) (twistCoordOfLog l W)).1]
  exact mul_pos (pow_pos (norm_pos_iff.2 hd) 2) hK.2

lemma traceSecondDeriv_initialDensity_pos_of_exp_mem_annulus {l t δ : ℝ} (hl : P.baseModulus / 2 < l) (hl0 : 0 < l) {W : ℂ} (hre : |W.re| < 3 / 4 * l)
    (hK : exp W ∈ annulusAwayFromOne P.constants δ) (hδ : 0 < δ) (hδl : Real.exp (-(3 / 2 * l)) * (Real.exp P.constants.terminalDepth + 2) < δ)
    (hT : IsSmoothNear (fun y => faceBaseDensity P.constants .horizontalDeck ((scaleOfModulus P.constants l, scaleOfModulus P.constants l), y)) (exp W) ∧
      0 < traceSecondDeriv (fun y => faceBaseDensity P.constants .horizontalDeck ((scaleOfModulus P.constants l, scaleOfModulus P.constants l), y)) (exp W)) : 0 < traceSecondDeriv (initialDensity P.constants l t) W := by
  have c1 : ContinuousAt (fun y : ℂ => |y.re|) W := by fun_prop
  have c2 : ContinuousAt (fun y : ℂ => ‖exp y - 1‖) W := by fun_prop
  have c3 : ContinuousAt (fun y : ℂ => ‖exp y‖) W := by fun_prop
  have hK2 : δ / 2 < ‖exp W - 1‖ := by linarith [hK.2.2]
  have hK3 : ‖exp W‖ < Real.exp P.constants.terminalDepth + 1 := by linarith [hK.2.1]
  have he : initialDensity P.constants l t =ᶠ[𝓝 W] fun y => faceBaseDensity P.constants .horizontalDeck ((scaleOfModulus P.constants l, scaleOfModulus P.constants l), exp y) + 2 * y.re := by
    filter_upwards [c1.eventually (gt_mem_nhds hre), c2.eventually (lt_mem_nhds hK2),
      c3.eventually (gt_mem_nhds hK3)] with y h1 h2 h3
    rw [faceBaseDensity_diag_eq_basePotential]
    have hne : exp y ≠ 1 := by intro h; rw [h, sub_self, norm_zero] at h2; linarith
    refine hU.initialDensity_eq_basePotential_add_two_mul_re l t hl y h1 hne ?_
    by_cases hq : exp y + 1 = 0
    · have : localCoordAtOne (exp y) = 0 := by simp [localCoordAtOne, hq]
      rw [this]; simp [logNorm]; linarith
    · have hN : 0 < ‖exp y + 1‖ := norm_pos_iff.2 hq
      have hN2 : ‖exp y + 1‖ < Real.exp P.constants.terminalDepth + 2 := by
        calc ‖exp y + 1‖ ≤ ‖exp y‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ < _ := by simp; linarith
      have hb : Real.exp (-(3 / 2 * l)) < ‖localCoordAtOne (exp y)‖ := by
        unfold localCoordAtOne
        rw [norm_div, norm_mul, lt_div_iff₀ hN]
        have h4 : Real.exp (-(3 / 2 * l)) * ‖exp y + 1‖ < Real.exp (-(3 / 2 * l)) * (Real.exp P.constants.terminalDepth + 2) :=
          mul_lt_mul_of_pos_left hN2 (Real.exp_pos _)
        simp; linarith
      unfold logNorm
      rw [← Real.log_exp (-(3 / 2 * l))]
      exact Real.log_lt_log (Real.exp_pos _) hb
  rw [traceSecondDeriv_congr he]
  have s0 := isSmoothNear_comp (f := fun y : ℂ => exp y) hT.1 (isSmoothNear_of_analyticAt analyticAt_cexp)
  obtain ⟨s2, l2, -⟩ := two_re_harmonic_and_gradNormSq_pos W
  rw [(hL.out.traceSecondDeriv_add_sub s0 s2).1, l2, add_zero, (hL.out.traceSecondDeriv_comp_analyticAt analyticAt_cexp hT.1).1, Complex.deriv_exp]
  exact mul_pos (pow_pos (norm_pos_iff.2 (exp_ne_zero W)) 2) hT.2
end

end MonopoleEquations.InitialDensityTraceSecondDeriv
