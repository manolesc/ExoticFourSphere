import MonopoleEquations.AreaEstimates.NeckFarRealPartBound
open scoped Topology Real ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.NeckAreaBound
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem measurable_localCoordAtOne_exp : Measurable fun W : ℂ => localCoordAtOne (exp W) := by
  unfold localCoordAtOne; fun_prop

theorem measurable_cuspDensity : Measurable cuspDensity :=
  (measurable_const.div ((measurable_norm.pow_const 2).mul
    ((Real.measurable_log.comp measurable_norm).pow_const 2))).ennreal_ofReal

theorem inv_sq_add_inv_sq_mul_div_sq_eq {K d n c L l : ℝ} (hn : 0 < n) (hc : 0 < c) (hL : L ≠ 0) (hL' : 2 * l + L ≠ 0) :
    K * (1 / (-L) ^ 2 + 1 / (2 * l - -L) ^ 2) * (d / n) ^ 2 =
      K * (d ^ 2 * (1 / (n ^ 2 * L ^ 2)) + (c * (d / n ^ 2)) ^ 2 * (1 / ((c * n⁻¹) ^ 2 * (-(2 * l) - L) ^ 2))) := by
  have h2 : -(2 * l) - L ≠ 0 := by intro h; apply hL'; linarith
  have h3 : 2 * l - -L ≠ 0 := by intro h; apply hL'; linarith
  field_simp
  ring

theorem initialAreaBoundNeck_of_standardHypotheses {P : LengthIndependentData} (hP : ProfileFunctionProperties) (hPI : LIntegralProductFormulas) (hAt : TwoArtanhHalfProperties) (hs : P.StandardHypotheses) : P.InitialAreaBoundNeck := by
  obtain ⟨hs3, hA, hl0⟩ := constants_bounds_of_standardHypotheses hs
  set K := π ^ 2 * P.constants.lengthOffset ^ 2 / 4 with hK_def
  have hK0 : 0 ≤ K := by positivity
  have hr : -Real.log (Real.exp (-1)) = 1 := by rw [Real.log_exp]; ring
  have hq : 0 ≤ 2 * π / -Real.log (Real.exp (-1)) := by rw [hr]; positivity
  refine ⟨K * (2 * π / -Real.log (Real.exp (-1)) + 2 * π / -Real.log (Real.exp (-1))), fun t l ht hl => ?_⟩
  have hl' : 100 * (P.constants.terminalDepth + P.constants.lengthOffset) ≤ l := le_trans hl0 hl
  have hl2 : P.baseModulus / 2 < l := by linarith
  have hA0 : (0 : ℝ) < P.constants.lengthOffset := by linarith
  set T : Set ℂ := {W | ‖W‖ < 1 ∧ W ≠ 0 ∧ P.constants.terminalDepth + 1 ≤ -logNorm (localCoordAtOne (exp W)) ∧
    -logNorm (localCoordAtOne (exp W)) ≤ 2 * l - (P.constants.terminalDepth + 1)} with hT_def
  have hlgm : Measurable fun W : ℂ => logNorm (localCoordAtOne (exp W)) :=
    Real.measurable_log.comp (measurable_norm.comp measurable_localCoordAtOne_exp)
  have hTm : MeasurableSet T :=
    (measurableSet_lt measurable_norm measurable_const).inter ((measurableSet_singleton (0 : ℂ)).compl.inter
      ((measurableSet_le measurable_const hlgm.neg).inter (measurableSet_le hlgm.neg measurable_const)))
  set ζf : ℂ → ℂ := fun W => localCoordAtOne (exp W) with hζf
  set c : ℝ := Real.exp (-(2 * l)) with hc_def
  have hc : 0 < c := Real.exp_pos _
  set Φf : ℂ → ℂ := fun W => (c : ℂ) * (localCoordAtOne (exp W))⁻¹ with hΦf
  have hζ0 : ∀ W ∈ T, ζf W ≠ 0 := by
    intro W hW h0
    have := hW.2.2.1
    simp only [hζf] at h0
    rw [h0, logNorm, norm_zero, Real.log_zero] at this
    linarith
  have hdζ : ∀ W ∈ T, HasDerivAt ζf (deriv ζf W) W := fun W hW =>
    (hAt.twoArtanhHalf_localCoord_exp W (by linarith [hW.1])).2.1.differentiableAt.hasDerivAt
  have hdΦ' : ∀ W ∈ T, HasDerivAt Φf ((c : ℂ) * (-(deriv ζf W) / ζf W ^ 2)) W := fun W hW =>
    ((hdζ W hW).inv (hζ0 W hW)).const_mul (c : ℂ)
  have hdΦ : ∀ W ∈ T, HasDerivAt Φf (deriv Φf W) W := fun W hW => by
    rw [(hdΦ' W hW).deriv]; exact hdΦ' W hW
  have hinjζ : InjOn ζf T := by
    intro W1 h1 W2 h2 he
    rw [← (hAt.twoArtanhHalf_localCoord_exp W1 (by linarith [h1.1])).1, ← (hAt.twoArtanhHalf_localCoord_exp W2 (by linarith [h2.1])).1]
    exact congrArg twoArtanhHalf he
  have hinjΦ : InjOn Φf T := by
    intro W1 h1 W2 h2 he
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have : (ζf W1)⁻¹ = (ζf W2)⁻¹ := mul_left_cancel₀ hc' he
    exact hinjζ h1 h2 (inv_inj.1 this)
  have hlogΦ : ∀ W ∈ T, Real.log ‖Φf W‖ = -(2 * l) - Real.log ‖ζf W‖ := by
    intro W hW
    have hn : 0 < ‖ζf W‖ := norm_pos_iff.2 (hζ0 W hW)
    simp only [hΦf, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    rw [Real.log_mul hc.ne' (inv_ne_zero hn.ne'), Real.log_inv, hc_def, Real.log_exp]
    rfl
  have hmapζ : ∀ W ∈ T, ‖ζf W‖ < Real.exp (-1) := by
    intro W hW
    have hn : 0 < ‖ζf W‖ := norm_pos_iff.2 (hζ0 W hW)
    rw [← Real.log_lt_iff_lt_exp hn]
    have := hW.2.2.1
    simp only [logNorm] at this
    change P.constants.terminalDepth + 1 ≤ -Real.log ‖ζf W‖ at this
    linarith
  have hmapΦ : ∀ W ∈ T, ‖Φf W‖ < Real.exp (-1) := by
    intro W hW
    have hn : 0 < ‖Φf W‖ := by
      simp only [hΦf, norm_mul, norm_inv]
      exact mul_pos (norm_pos_iff.2 (by exact_mod_cast hc.ne')) (inv_pos.2 (norm_pos_iff.2 (hζ0 W hW)))
    rw [← Real.log_lt_iff_lt_exp hn, hlogΦ W hW]
    have := hW.2.2.2
    simp only [logNorm] at this
    change -Real.log ‖ζf W‖ ≤ 2 * l - (P.constants.terminalDepth + 1) at this
    linarith
  have he1 : (0 : ℝ) < Real.exp (-1) := Real.exp_pos _
  have he2 : Real.exp (-1) < 1 := (Real.exp_lt_exp.2 (by norm_num : (-1 : ℝ) < 0)).trans_eq Real.exp_zero
  have I1 := lintegral_normSq_deriv_mul_cuspDensity_le hPI hTm hdζ hinjζ he1 he2 hmapζ
  have I2 := lintegral_normSq_deriv_mul_cuspDensity_le hPI hTm hdΦ hinjΦ he1 he2 hmapΦ
  have hm1 : Measurable fun W => ENNReal.ofReal (Complex.normSq (deriv ζf W)) * cuspDensity (ζf W) :=
    (Complex.continuous_normSq.measurable.comp (measurable_deriv ζf)).ennreal_ofReal.mul
      (measurable_cuspDensity.comp measurable_localCoordAtOne_exp)
  have hpt : ∀ W ∈ T, ENNReal.ofReal (Real.exp (initialDensity P.constants l t W)) ≤ ENNReal.ofReal K *
      (ENNReal.ofReal (Complex.normSq (deriv ζf W)) * cuspDensity (ζf W) +
        ENNReal.ofReal (Complex.normSq (deriv Φf W)) * cuspDensity (Φf W)) := by
    intro W hW
    have hz : localCoordAtOne (exp W) ≠ 0 := hζ0 W hW
    have hn : 0 < ‖localCoordAtOne (exp W)‖ := norm_pos_iff.2 hz
    have hd0 : deriv (fun y => localCoordAtOne (exp y)) W ≠ 0 := (hAt.twoArtanhHalf_localCoord_exp W (by linarith [hW.1])).2.2
    have hUA := hs.initialDensityProperties.initialDensity_eq_neckProfile_of_near_zero l t hl2 W hW.1 hW.2.1 hW.2.2.1 hW.2.2.2
    have hla1 : P.constants.terminalDepth + 1 ≤ -Real.log ‖localCoordAtOne (exp W)‖ := hW.2.2.1
    have hla2 : -Real.log ‖localCoordAtOne (exp W)‖ ≤ 2 * l - (P.constants.terminalDepth + 1) := hW.2.2.2
    have hprof := exp_selfInteractionTerm_add_farInteractionTerm_le hP (l := l) hA0 (x := -Real.log ‖localCoordAtOne (exp W)‖) (by linarith) (by linarith)
    have htl : scaleOfModulus P.constants l = (2 * l + 2 * P.constants.lengthOffset)⁻¹ := rfl
    have hq : Real.exp (2 * logNorm (deriv (fun y => localCoordAtOne (exp y)) W / localCoordAtOne (exp W))) =
        (‖deriv (fun y => localCoordAtOne (exp y)) W‖ / ‖localCoordAtOne (exp W)‖) ^ 2 := by
      rw [logNorm, norm_div, two_mul, Real.exp_add, Real.exp_log (div_pos (norm_pos_iff.2 hd0) hn), sq]
    have hdΦe : deriv Φf W = (c : ℂ) * (-(deriv (fun y => localCoordAtOne (exp y)) W) / localCoordAtOne (exp W) ^ 2) := (hdΦ' W hW).deriv
    have hΦn : ‖Φf W‖ = c * ‖localCoordAtOne (exp W)‖⁻¹ := by
      simp only [hΦf, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    have hlΦ := hlogΦ W hW
    have hlg : logNorm (localCoordAtOne (exp W)) = Real.log ‖localCoordAtOne (exp W)‖ := rfl
    rw [hUA, htl, hlg, Real.exp_add, hq]
    unfold cuspDensity
    rw [← ENNReal.ofReal_mul (Complex.normSq_nonneg _), ← ENNReal.ofReal_mul (Complex.normSq_nonneg _),
      ← ENNReal.ofReal_add (mul_nonneg (Complex.normSq_nonneg _) (div_nonneg zero_le_one (by positivity)))
        (mul_nonneg (Complex.normSq_nonneg _) (div_nonneg zero_le_one (by positivity))), ← ENNReal.ofReal_mul hK0]
    apply ENNReal.ofReal_le_ofReal
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hlΦ, hΦn, hdΦe]
    simp only [ζf, norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    have hL : Real.log ‖localCoordAtOne (exp W)‖ ≠ 0 := by intro h; rw [h] at hla1; linarith
    have hL' : 2 * l + Real.log ‖localCoordAtOne (exp W)‖ ≠ 0 := by intro h; linarith
    calc _ ≤ _ := mul_le_mul_of_nonneg_right hprof (sq_nonneg _)
      _ = _ := inv_sq_add_inv_sq_mul_div_sq_eq hn hc hL hL'
  show ∫⁻ W in fundamentalRectangle l ∩ offPunctures l ∩ T, ENNReal.ofReal (Real.exp (initialDensity P.constants l t W)) ≤ _
  calc ∫⁻ W in fundamentalRectangle l ∩ offPunctures l ∩ T, ENNReal.ofReal (Real.exp (initialDensity P.constants l t W))
        ≤ ∫⁻ W in T, ENNReal.ofReal (Real.exp (initialDensity P.constants l t W)) := lintegral_mono_set inter_subset_right
    _ ≤ ∫⁻ W in T, ENNReal.ofReal K *
      (ENNReal.ofReal (Complex.normSq (deriv ζf W)) * cuspDensity (ζf W) +
        ENNReal.ofReal (Complex.normSq (deriv Φf W)) * cuspDensity (Φf W)) := setLIntegral_mono' hTm hpt
    _ = ENNReal.ofReal K * ((∫⁻ W in T, ENNReal.ofReal (Complex.normSq (deriv ζf W)) * cuspDensity (ζf W)) +
        ∫⁻ W in T, ENNReal.ofReal (Complex.normSq (deriv Φf W)) * cuspDensity (Φf W)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm1]
    _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (2 * π / -Real.log (Real.exp (-1))) +
        ENNReal.ofReal (2 * π / -Real.log (Real.exp (-1)))) := by gcongr
    _ = _ := by rw [← ENNReal.ofReal_add hq hq, ← ENNReal.ofReal_mul hK0]

end MonopoleEquations.NeckAreaBound
