import MonopoleEquations.ControlledCharts.BasePotentialErrorTerms
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LogEndCoordinateBounds
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem traceSecondDeriv_basePotential_pos (c : ConstantChoice) (hs1 : 4 ≤ c.initialDepth) (hs0 : depthThreshold c.parameters ≤ c.initialDepth) (hA : 1 ≤ c.lengthOffset) (hs3 : c.initialDepth + 3 ≤ c.terminalDepth)
    (hsm : ∀ a, 1 ≤ a → ∀ D j (w : ℂ), w ≠ 0 → w ≠ 1 → IsSmoothNear (fun w => smoothRamp a (endDepth D j w)) w)
    (hone : ∀ D (w : ℂ) j j', j ≠ j' → depthThreshold c.parameters ≤ endDepth D j w → endDepth D j' w ≤ 2)
    (hpot : ∀ D (w : ℂ), w ≠ 0 → w ≠ 1 → IsSmoothNear (c.basePotential 0 D) w)
    (huP : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear pantsLogDensity w ∧ 0 < traceSecondDeriv pantsLogDensity w)
    (hB : ∀ D j (w : ℂ), w ≠ 0 → w ≠ 1 → c.initialDepth ≤ endDepth D j w → endDepth D j w ≤ c.initialDepth + 1 →
      2 * |traceSecondDeriv (fun w => smoothRamp c.initialDepth (endDepth D j w)) w| < c.lengthOffset * traceSecondDeriv pantsLogDensity w)
    (hC : ∀ D j, ∃ (ρ : ℂ → ℝ) (r C : ℝ), 0 < r ∧ 0 ≤ C ∧ (∀ s : ℂ, ‖s‖ < r → IsSmoothNear ρ s ∧ |ρ s| ≤ C * ‖s‖ ∧
      ‖fderiv ℝ ρ s‖ ≤ C ∧ |traceSecondDeriv ρ s| ≤ C ∧ (s ≠ 0 → pantsEndLogDensity D j (cornerCoordinates D j (1, s)).2 = ρ s)) ∧
      Real.exp (-(c.terminalDepth - 1) / 2) < r ∧ ∀ b, c.terminalDepth ≤ b → C * (1 + 10 * smoothStepBoundConst) * Real.exp (-b / 2) * (c.lengthOffset + b) ^ 2 < 2)
    (D : TubeFace) (w : ℂ) (hw0 : w ≠ 0) (hw1 : w ≠ 1) : 0 < traceSecondDeriv (c.basePotential 0 D) w := by
  have hA0 : 0 < c.lengthOffset := by linarith
  have hs30 : 0 < c.terminalDepth := by linarith
  by_cases hall : ∀ j, endDepth D j w < c.initialDepth
  · have hev : ∀ᶠ w' in 𝓝 w, ∀ j, c.neighbourDepth D j w' = 0 :=
      eventually_all.2 fun j => eventually_smoothRamp_endDepth_eq_zero_of_lt (by linarith) hsm hw0 hw1 (hall j)
    have e : c.basePotential 0 D =ᶠ[𝓝 w] pantsLogDensity := by
      filter_upwards [hev] with w' h'
      have e0 : smoothStep (0 - c.terminalDepth) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [basePotential_zero]; simp only [h', logRatioTermAtZero_zero hA0.ne', e0]; simp
    rw [(traceSecondDerivRules_holds.traceSecondDeriv_congr_of_eventuallyEq e).1]; exact (huP w hw0 hw1).2
  obtain ⟨j, hj⟩ := not_forall.1 hall
  replace hj : c.initialDepth ≤ endDepth D j w := not_lt.1 hj
  have hoth : ∀ j', j' ≠ j → endDepth D j' w ≤ 2 := fun j' hj' => hone D w j j' (Ne.symm hj') (by linarith)
  by_cases hb1 : endDepth D j w ≤ c.initialDepth + 1
  · have hoth' : ∀ᶠ w' in 𝓝 w, ∀ j', j' ≠ j → c.neighbourDepth D j' w' = 0 := by
      refine eventually_all.2 fun j' => ?_
      by_cases hj' : j' = j
      · exact Eventually.of_forall fun _ h => absurd hj' h
      · filter_upwards [eventually_smoothRamp_endDepth_eq_zero_of_lt (by linarith) hsm hw0 hw1
          (by linarith [hoth j' hj'] : endDepth D j' w < c.initialDepth)] with w' h' _ using h'
    have hsmj := hsm c.initialDepth (by linarith) D j w hw0 hw1
    have hlbw : c.neighbourDepth D j w < c.terminalDepth := by
      have := smoothRamp_le_self (a := c.initialDepth) (y := endDepth D j w) (by linarith)
      simp only [ConstantChoice.neighbourDepth]; linarith
    have hlbc : ∀ᶠ w' in 𝓝 w, c.neighbourDepth D j w' < c.terminalDepth :=
      hsmj.self_of_nhds.continuousAt.eventually (Iio_mem_nhds hlbw)
    have e : c.basePotential 0 D =ᶠ[𝓝 w] fun w' => pantsLogDensity w' + logRatioTermAtZero c.lengthOffset (c.neighbourDepth D j w') := by
      filter_upwards [hoth', hlbc] with w' h1 h2
      have e0 : smoothStep (c.neighbourDepth D j w' - c.terminalDepth) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [basePotential_zero_of_neighbourDepth_eq_zero_of_ne c hA0 hs30 D j w' h1, e0]; ring
    have hlb0 : 0 ≤ c.neighbourDepth D j w := smoothRamp_nonneg (by linarith)
    have hFs : IsSmoothNear (fun w' => logRatioTermAtZero c.lengthOffset (c.neighbourDepth D j w')) w :=
      isSmoothNear_comp (g := logRatioTermAtZero c.lengthOffset) (f := c.neighbourDepth D j) (isSmoothNear_logRatioTermAtZero hA0 (by linarith)) hsmj
    rw [(traceSecondDerivRules_holds.traceSecondDeriv_congr_of_eventuallyEq e).1, (traceSecondDerivRules_holds.traceSecondDeriv_add_sub (huP w hw0 hw1).1 hFs).1]
    have hge := le_traceSecondDeriv_logRatioTermAtZero_comp hA0 hsmj (by linarith : 0 < c.lengthOffset + c.neighbourDepth D j w)
    have hBw := hB D j w hw0 hw1 hj hb1
    show 0 < traceSecondDeriv pantsLogDensity w + traceSecondDeriv (fun y => logRatioTermAtZero c.lengthOffset (smoothRamp c.initialDepth (endDepth D j y))) w
    have hlb0' : 0 ≤ smoothRamp c.initialDepth (endDepth D j w) := hlb0
    set L := traceSecondDeriv (fun w => smoothRamp c.initialDepth (endDepth D j w)) w
    have k1 : -(2 / (c.lengthOffset + smoothRamp c.initialDepth (endDepth D j w))) * |L| ≤ -2 / (c.lengthOffset + smoothRamp c.initialDepth (endDepth D j w)) * L := by
      rw [neg_div, neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left (le_abs_self L) (by positivity)
    have k2 : 2 / (c.lengthOffset + smoothRamp c.initialDepth (endDepth D j w)) * |L| ≤ 2 / c.lengthOffset * |L| :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) hA0 (by linarith)) (abs_nonneg _)
    have k3 : 2 / c.lengthOffset * |L| < traceSecondDeriv pantsLogDensity w := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hA0]; linarith
    linarith
  · replace hb1 : c.initialDepth + 1 < endDepth D j w := not_le.1 hb1
    obtain ⟨hhl, hre, -⟩ := logEndBasePoint_logEndBasePointInv_and_re_im D j w hw0 hw1 (by linarith)
    set l := logEndBasePointInv D j w with hldef
    set m := neighborFaceMultiplicity D j with hmdef
    have hm : m = 1 ∨ m = 2 := neighborFaceMultiplicity_eq_one_or_two D j
    have hm0 : 0 < m := by rcases hm with h | h <;> rw [h] <;> norm_num
    have hm2 : m ≤ 2 := by rcases hm with h | h <;> rw [h] <;> norm_num
    have hm1 : 1 ≤ m := by rcases hm with h | h <;> rw [h] <;> norm_num
    set b := endDepth D j w with hbdef
    have hbm : -m * l.re + 0 = b := by rw [hre]; field_simp; simp
    have hlre : l.re < -1 := by
      by_contra h; push_neg at h
      nlinarith [mul_nonneg hm0.le (by linarith : 0 ≤ l.re + 1)]
    have hl0 : l.re < 0 := by linarith
    have hre2 : l.re ≤ -b / 2 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - m) (by linarith : 0 ≤ -l.re)]
    have hgood := logEndBasePoint_ne_zero_ne_one_analyticAt_endDepth_eq D j l hlre
    have h1 : ∀ᶠ l' in 𝓝 l, l'.re < -1 := Complex.continuous_re.continuousAt.eventually (Iio_mem_nhds hlre)
    have hcm : Continuous fun l' : ℂ => -m * l'.re + 0 := by fun_prop
    have h2 : ∀ᶠ l' in 𝓝 l, c.initialDepth + 1 < -m * l'.re + 0 :=
      hcm.continuousAt.eventually (Ioi_mem_nhds (by beta_reduce; rw [hbm]; exact hb1))
    have hUf : ∀ l', l'.re < -1 → c.initialDepth + 1 < -m * l'.re + 0 → c.basePotential 0 D (logEndBasePoint D j l') =
        pantsLogDensity (logEndBasePoint D j l') - smoothStep (-m * l'.re + -c.terminalDepth) * pantsEndLogDensity D j (logEndBasePoint D j l') + logRatioTermAtZero c.lengthOffset (-m * l'.re + 0) := by
      intro l' a1 a2
      have hbd := (logEndBasePoint_ne_zero_ne_one_analyticAt_endDepth_eq D j l' a1).2.2.2
      have hbd' : endDepth D j (logEndBasePoint D j l') = -m * l'.re + 0 := by rw [hbd]; ring
      have hlbj : c.neighbourDepth D j (logEndBasePoint D j l') = -m * l'.re + 0 := by
        simp only [ConstantChoice.neighbourDepth]; rw [hbd']; exact smoothRamp_eq_self_of_add_one_le (by linarith)
      have hzero : ∀ j', j' ≠ j → c.neighbourDepth D j' (logEndBasePoint D j l') = 0 := fun j' hj' => by
        simp only [ConstantChoice.neighbourDepth]; apply smoothRamp_eq_zero_of_le
        have := hone D (logEndBasePoint D j l') j j' (Ne.symm hj') (by rw [hbd']; linarith); linarith
      rw [basePotential_zero_of_neighbourDepth_eq_zero_of_ne c hA0 hs30 D j _ hzero, hlbj, show -m * l'.re + 0 - c.terminalDepth = -m * l'.re + -c.terminalDepth by ring]
    have hhol := traceSecondDerivRules_holds.traceSecondDeriv_comp_analyticAt hgood.2.2.1 (hpot D (logEndBasePoint D j l) hgood.1 hgood.2.1)
    suffices hpos : 0 < traceSecondDeriv (fun y => c.basePotential 0 D (logEndBasePoint D j y)) l by
      rw [hhol.1] at hpos
      rw [← hhl]
      by_contra hn; push_neg at hn
      linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ‖deriv (logEndBasePoint D j) l‖) hn]
    have hP : IsSmoothNear (fun l' => pantsLogDensity (logEndBasePoint D j l')) l :=
      isSmoothNear_comp (g := pantsLogDensity) (f := logEndBasePoint D j) (huP _ hgood.1 hgood.2.1).1 (isSmoothNear_of_analyticAt hgood.2.2.1)
    have hPl : 0 ≤ traceSecondDeriv (fun l' => pantsLogDensity (logEndBasePoint D j l')) l := by
      rw [(traceSecondDerivRules_holds.traceSecondDeriv_comp_analyticAt hgood.2.2.1 (huP _ hgood.1 hgood.2.1).1).1]
      exact mul_nonneg (sq_nonneg _) (huP _ hgood.1 hgood.2.1).2.le
    have haffQ := isSmoothNear_and_derivs_affine_re (-m) 0 l
    have hpos' : 0 < c.lengthOffset + (-m * l.re + 0) := by rw [hbm]; linarith
    have hQ : IsSmoothNear (fun l' : ℂ => logRatioTermAtZero c.lengthOffset (-m * l'.re + 0)) l :=
      isSmoothNear_comp (g := logRatioTermAtZero c.lengthOffset) (f := fun l' : ℂ => -m * l'.re + 0) (isSmoothNear_logRatioTermAtZero hA0 hpos') haffQ.1
    have hQl : traceSecondDeriv (fun l' : ℂ => logRatioTermAtZero c.lengthOffset (-m * l'.re + 0)) l = 2 / (c.lengthOffset + b) ^ 2 * m ^ 2 := by
      rw [traceSecondDeriv_logRatioTermAtZero_comp hA0 haffQ.1 hpos', haffQ.2.1, haffQ.2.2, hbm]; ring
    have hbpos : 0 < c.lengthOffset + b := by linarith
    have hQpos : 2 / (c.lengthOffset + b) ^ 2 ≤ traceSecondDeriv (fun l' : ℂ => logRatioTermAtZero c.lengthOffset (-m * l'.re + 0)) l := by
      rw [hQl]
      have : (1 : ℝ) ≤ m ^ 2 := by nlinarith
      have h0 : 0 < 2 / (c.lengthOffset + b) ^ 2 := by positivity
      nlinarith [mul_nonneg h0.le (by linarith : (0 : ℝ) ≤ m ^ 2 - 1)]
    have h0 : 0 < 2 / (c.lengthOffset + b) ^ 2 := by positivity
    by_cases hb3 : b < c.terminalDepth
    · have h3 : ∀ᶠ l' in 𝓝 l, -m * l'.re + 0 < c.terminalDepth :=
        hcm.continuousAt.eventually (Iio_mem_nhds (by beta_reduce; rw [hbm]; exact hb3))
      have e : (fun y => c.basePotential 0 D (logEndBasePoint D j y)) =ᶠ[𝓝 l]
          fun l' => pantsLogDensity (logEndBasePoint D j l') + logRatioTermAtZero c.lengthOffset (-m * l'.re + 0) := by
        filter_upwards [h1, h2, h3] with l' a1 a2 a3
        have e0 : smoothStep (-m * l'.re + -c.terminalDepth) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [hUf l' a1 a2, e0]; ring
      rw [(traceSecondDerivRules_holds.traceSecondDeriv_congr_of_eventuallyEq e).1, (traceSecondDerivRules_holds.traceSecondDeriv_add_sub hP hQ).1]
      linarith
    · replace hb3 : c.terminalDepth ≤ b := not_lt.1 hb3
      obtain ⟨ρ, r, C, hr, hC0, hρ, hr3, hbig⟩ := hC D j
      have h3 : ∀ᶠ l' in 𝓝 l, c.terminalDepth - 1 < -m * l'.re + 0 :=
        hcm.continuousAt.eventually (Ioi_mem_nhds (by beta_reduce; rw [hbm]; linarith))
      have hsmall : ∀ l' : ℂ, l'.re < -1 → c.terminalDepth - 1 < -m * l'.re + 0 → ‖Complex.exp l'‖ < r := by
        intro l' a1 a3
        rw [Complex.norm_exp]
        have : l'.re ≤ -(c.terminalDepth - 1) / 2 := by
          nlinarith [mul_nonneg (by linarith : 0 ≤ 2 - m) (by linarith : 0 ≤ -l'.re)]
        calc Real.exp l'.re ≤ Real.exp (-(c.terminalDepth - 1) / 2) := Real.exp_le_exp.2 this
          _ < r := hr3
      have e : (fun y => c.basePotential 0 D (logEndBasePoint D j y)) =ᶠ[𝓝 l] fun l' =>
          pantsLogDensity (logEndBasePoint D j l') - smoothStep (-m * l'.re + -c.terminalDepth) * ρ (Complex.exp l') + logRatioTermAtZero c.lengthOffset (-m * l'.re + 0) := by
        filter_upwards [h1, h2, h3] with l' a1 a2 a3
        have er : pantsEndLogDensity D j (logEndBasePoint D j l') = ρ (Complex.exp l') :=
          (hρ _ (hsmall l' a1 a3)).2.2.2.2 (Complex.exp_ne_zero _)
        rw [hUf l' a1 a2, er]
      have hsl := hsmall l hlre (by rw [hbm]; linarith)
      have hT := isSmoothNear_and_bound_smoothStep_mul_comp_exp (s3 := c.terminalDepth) hm0.le hm2 hl0.le hC0 (hρ _ hsl).1 (hρ _ hsl).2.1 (hρ _ hsl).2.2.1
        (hρ _ hsl).2.2.2.1
      rw [(traceSecondDerivRules_holds.traceSecondDeriv_congr_of_eventuallyEq e).1, (traceSecondDerivRules_holds.traceSecondDeriv_add_sub (isSmoothNear_sub hP hT.1) hQ).1,
        (traceSecondDerivRules_holds.traceSecondDeriv_add_sub hP hT.1).2]
      have hTb := abs_le.1 hT.2
      have hK : C * (1 + 10 * smoothStepBoundConst) * Real.exp l.re < 2 / (c.lengthOffset + b) ^ 2 := by
        have hbig' := hbig b hb3
        have hKnn : 0 ≤ C * (1 + 10 * smoothStepBoundConst) := mul_nonneg hC0 (by linarith [abs_derivs_smoothStep_le_smoothStepBoundConst.1])
        have hexp : Real.exp l.re ≤ Real.exp (-b / 2) := Real.exp_le_exp.2 hre2
        rw [lt_div_iff₀ (by positivity)]
        calc C * (1 + 10 * smoothStepBoundConst) * Real.exp l.re * (c.lengthOffset + b) ^ 2
            ≤ C * (1 + 10 * smoothStepBoundConst) * Real.exp (-b / 2) * (c.lengthOffset + b) ^ 2 := by gcongr
          _ < 2 := hbig'
      linarith

end MonopoleEquations.LogEndCoordinateBounds
