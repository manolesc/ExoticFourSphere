import MonopoleEquations.CuspNeckDensities.EndRegionNeckChartDensity
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.EndRegionCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem four_lt_collarMargin (P : LengthIndependentData) (hP : P.StandardHypotheses) : 4 < P.collarMargin := by
  have ok := hP.isAdmissible
  have := ok.hundred_mul_terminalDepth_add_lengthOffset_le; have := ok.twenty_le_initialDepth; have := ok.initialDepth_add_two_le_terminalDepth; have := ok.one_le_lengthOffset; have := ok.one_le_neckShift
  simp only [LengthIndependentData.collarMargin, LengthIndependentData.bumpRadius]; nlinarith

theorem hundred_lt_baseModulus (P : LengthIndependentData) (hP : P.StandardHypotheses) : 100 < P.baseModulus := by
  have ok := hP.isAdmissible
  have := ok.hundred_mul_terminalDepth_add_lengthOffset_le; have := ok.twenty_le_initialDepth; have := ok.initialDepth_add_two_le_terminalDepth; have := ok.one_le_lengthOffset
  nlinarith

set_option maxHeartbeats 1600000 in
theorem hasEndNeckCharts [Fact SmoothDiffeoFamilyClosure] [Fact TraceSecondDerivRules] [Fact CarriesHolomorphicallySpec] [Fact TwoLogCosecantProfileProperties] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp]
    (P : LengthIndependentData) (hP : P.StandardHypotheses) : P.HasEndNeckCharts := by
  have hmg := four_lt_collarMargin P hP
  have hl0 := hundred_lt_baseModulus P hP
  have hss := hP.isAdmissible.one_le_neckShift
  set sc : ℝ := (2 * P.collarMargin)⁻¹ with hsc
  have hsc0 : 0 < sc := by positivity
  have hscm : P.collarMargin * sc = 1 / 2 := by rw [hsc]; field_simp
  have hsc1 : sc ≤ 1 / 8 := by nlinarith
  set c0 : ℝ := P.massConst + 2 * Real.log sc with hc0
  obtain ⟨CU, hCU1, hCU⟩ := exists_jetBoundedOn_of_hasUniformDerivBounds (hasUniformDerivBounds_neckChartDensity c0)
  obtain ⟨CZ, hCZ1, hCZ⟩ := exists_jetBoundedOn_of_hasUniformDerivBounds (hasUniformDerivBounds_affine 15 (fun _ : Unit => ({0} : Set ℝ) ×ˢ ball (0 : ℂ) 1)
    (fun _ => (0 : ℂ)) (fun _ => ContinuousLinearMap.snd ℝ ℝ ℂ) 1
    (fun _ => ⟨ContinuousLinearMap.norm_snd_le _ _ _, fun x hx => by
      simpa using (le_of_lt (mem_ball_zero_iff.1 hx.2))⟩))
  have hZh : JetBoundedOn 15 CZ (({0} : Set ℝ) ×ˢ ball (0 : ℂ) 1) (fun p : ℝ × ℂ => p.2) := by
    have := hCZ (); simpa using this
  set CL : ℝ := 25 / (32 * sc ^ 2) with hCL
  set C : ℝ := max (max CU CZ) (max CL 1) with hC
  have hC1 : 1 ≤ C := le_max_of_le_right (le_max_right _ _)
  have hCU' : CU ≤ C := le_max_of_le_left (le_max_left _ _)
  have hCZ' : CZ ≤ C := le_max_of_le_left (le_max_right _ _)
  have hCL' : CL ≤ C := le_max_of_le_right (le_max_left _ _)
  refine ⟨C, hC1, ?_⟩
  intro t B hB x0 hx0
  obtain ⟨Zi, hZic, hZc, hR, hL⟩ := exists_contDiff_inverse_complexCoordinate_six P hP hB
  set Z0 := P.complexCoordinate 6 B x0 with hZ0
  set a := P.collarLength B / 2 - |Z0.re| with ha_def
  have ha' : a = P.collarLength B / 2 - |Z0.re| := rfl
  have ha : P.collarMargin ≤ a := by linarith
  have ha0 : 0 < a := by linarith
  have haAB : a ≤ P.collarLength B / 2 := by have := abs_nonneg Z0.re; linarith
  have hAB : 0 < P.collarLength B := by linarith
  have hABd : P.collarLength B = P.baseModulus / 2 + B + 2 * P.sliceParam := by simp only [LengthIndependentData.collarLength, LengthIndependentData.halfBaseModulus]
  have hmgd : P.collarMargin = P.baseModulus / 4 + 2 * P.sliceParam + (P.baseModulus + 10) + 2 := by simp only [LengthIndependentData.collarMargin, LengthIndependentData.bumpRadius]
  set ε : ℝ := if 0 ≤ Z0.re then 1 else -1 with hε_def
  have hε : ε * Z0.re = |Z0.re| := by
    by_cases h : 0 ≤ Z0.re
    · simp [ε, h, abs_of_nonneg h]
    · simp [ε, h, abs_of_neg (not_le.1 h)]
  have hεa : |ε| = 1 := by by_cases h : 0 ≤ Z0.re <;> simp [ε, h]
  set e : ℝ := ε * sc with he_def
  have he' : e = ε * sc := rfl
  have hea : |e| = sc := by rw [he', abs_mul, hεa, one_mul, abs_of_pos hsc0]
  set r : ℝ := a * sc with hr_def
  have hr' : r = a * sc := rfl
  have hr : 0 < r := by positivity
  let i : NeckChartParams := ⟨(((P.collarLength B)⁻¹, a), e), inv_nonneg.2 hAB.le, ha0,
    by show (P.collarLength B)⁻¹ * a ≤ 1 / 2; rw [inv_mul_le_iff₀ hAB]; linarith,
    by show |e| ≤ 1 / 4; rw [hea]; linarith⟩
  have hNG : ∀ σ y, neckChartDensity c0 i (σ, y) = twoLogCosecantProfile (P.collarLength B)⁻¹ (a + -(a * e) * y.re) + (2 * Real.log a + c0) := by
    intro σ y
    show twoLogCosecantProfile ((P.collarLength B)⁻¹ * 1) (a * (1 - e * y.re)) + 2 * Real.log a + c0 = _
    rw [mul_one, show a * (1 - e * y.re) = a + -(a * e) * y.re by ring]; ring
  have hZψ : ∀ ξ, P.complexCoordinate 6 B (Zi (Z0 + (r : ℂ) * ξ)) = Z0 + r * ξ := fun ξ => hR _
  have hreψ : ∀ ξ, (P.complexCoordinate 6 B (Zi (Z0 + (r : ℂ) * ξ))).re = Z0.re + r * ξ.re := by intro ξ; rw [hZψ]; simp
  have hstrip : ∀ ξ ∈ ball (0 : ℂ) 1, |(P.complexCoordinate 6 B (Zi (Z0 + (r : ℂ) * ξ))).re| < P.collarLength B / 2 - P.collarMargin + 1 := by
    intro ξ hξ; rw [hreψ]
    have h1 : |ξ.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm ξ) (mem_ball_zero_iff.1 hξ)
    have h2 : |Z0.re + r * ξ.re| ≤ |Z0.re| + r * |ξ.re| := by
      have := abs_add_le Z0.re (r * ξ.re); rwa [abs_mul, abs_of_pos hr] at this
    have h3 : r * |ξ.re| < r := by nlinarith [abs_nonneg ξ.re]
    have h4 : a * sc ≤ a - P.collarMargin + 1 / 2 := by nlinarith
    linarith
  have hVo : IsOpen {x | |(P.complexCoordinate 6 B x).re| < P.collarLength B / 2 - P.collarMargin + 1} :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_re.comp hZc.continuous)) continuous_const
  have hV : ∀ x, |(P.complexCoordinate 6 B x).re| < P.collarLength B / 2 - P.collarMargin + 1 → x ∈ offPunctures P.baseModulus ∧ P.cuspDepthOfData x = 0 ∧
      ∀ t', P.density t' 6 B x = twoLogCosecantProfile (P.collarLength B)⁻¹ (P.collarLength B / 2 - |(P.complexCoordinate 6 B x).re|) + P.massConst := fun x hx =>
    ⟨(hP.densityProperties.density_eq_twoLogCosecantProfile_of_collar t B hB 6 le_rfl x hx.le).1, (hP.densityProperties.density_eq_twoLogCosecantProfile_of_collar t B hB 6 le_rfl x hx.le).2.1,
      fun t' => (hP.densityProperties.density_eq_twoLogCosecantProfile_of_collar t' B hB 6 le_rfl x hx.le).2.2⟩
  have hbe0 : ∀ ξ ∈ ball (0 : ℂ) 1, ∀ᶠ x in 𝓝 (Zi (Z0 + (r : ℂ) * ξ)), P.cuspDepthOfData x = 0 := fun ξ hξ =>
    Filter.eventually_of_mem (hVo.mem_nhds (hstrip ξ hξ)) fun x hx => (hV x hx).2.1
  have hball : ∀ ξ ∈ ball (0 : ℂ) 1, ∀ᶠ y in 𝓝 ξ, y ∈ ball (0 : ℂ) 1 := fun ξ hξ =>
    isOpen_ball.mem_nhds hξ
  have hbeψ : ∀ ξ ∈ ball (0 : ℂ) 1, P.cuspDepthOfData (Zi (Z0 + (r : ℂ) * ξ)) = 0 := fun ξ hξ => (hV _ (hstrip ξ hξ)).2.1
  have hx0ψ : Zi (Z0 + (r : ℂ) * 0) = x0 := by simp [hL, Z0]
  have hbx0 : P.cuspDepthOfData x0 = 0 := by rw [← hx0ψ]; exact hbeψ 0 (mem_ball_self one_pos)
  refine ⟨fun ξ => Zi (Z0 + (r : ℂ) * ξ), fun p => p.2, fun _ => 0, neckChartDensity c0 i, fun _ => 0, fun _ => 0, ?_⟩
  refine ⟨hx0ψ, fun ξ hξ => (hV _ (hstrip ξ hξ)).1, contDiffOn_const, fun ξ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨jetBoundedOn_mono hZh hCZ', jetBoundedOn_of_eventuallyEq_zero (by linarith) (fun _ _ => Filter.EventuallyEq.rfl),
      jetBoundedOn_mono (hCU i) hCU', jetBoundedOn_of_eventuallyEq_zero (by linarith) (fun _ _ => Filter.EventuallyEq.rfl)⟩
  · intro σ _ ξ _ v
    show ‖v‖ ≤ C * ‖fderiv ℝ (fun y : ℂ => y) ξ v‖
    rw [fderiv_fun_id]
    simp only [ContinuousLinearMap.coe_id', id_eq]
    nlinarith [norm_nonneg v]
  · intro σ _ ξ hξ
    refine carriesHolomorphicallyAt_rescaled_of_eventuallyEq (D' := P.fibreData t 6 B) hZic hR hr ?_ ?_
    · filter_upwards [hball ξ hξ] with y hy
      rw [fibreData_logDensity, (hV _ (hstrip y hy)).2.2 t, hreψ, hNG]
      have hy1 : |y.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm y) (mem_ball_zero_iff.1 hy)
      set w := a + -(a * e) * y.re with hw
      have hey : |e * y.re| ≤ 1 / 8 := by
        rw [abs_mul, hea]; nlinarith [abs_nonneg y.re]
      have hw0 : 0 < w := by
        have := le_abs_self (e * y.re)
        have : w = a * (1 - e * y.re) := by rw [hw]; ring
        rw [this]; apply mul_pos ha0; linarith
      have hwAB : w < P.collarLength B := by
        have := neg_abs_le (e * y.re)
        have : w = a * (1 - e * y.re) := by rw [hw]; ring
        rw [this]; nlinarith
      have hvw : w = P.collarLength B / 2 - ε * (Z0.re + r * y.re) := by
        rw [hw, he', hr']; linear_combination hε + ha'
      have hab : |Z0.re + r * y.re| = |ε * (Z0.re + r * y.re)| := by rw [abs_mul, hεa, one_mul]
      have key : twoLogCosecantProfile (P.collarLength B)⁻¹ (P.collarLength B / 2 - |Z0.re + r * y.re|) = twoLogCosecantProfile (P.collarLength B)⁻¹ w := by
        rw [hab]
        rcases le_or_gt 0 (ε * (Z0.re + r * y.re)) with h | h
        · rw [abs_of_nonneg h, hvw]
        · rw [abs_of_neg h, show P.collarLength B / 2 - -(ε * (Z0.re + r * y.re)) = P.collarLength B - w by rw [hvw]; ring]
          exact (Fact.out : TwoLogCosecantProfileProperties).apply_sub_eq _ _ hw0 hwAB
      rw [key, hr', Real.log_mul ha0.ne' hsc0.ne', hc0]; ring
    · filter_upwards [hball ξ hξ] with y hy
      have h0 : (fun x => ((-(P.cuspDepthOfData x) / 2 : ℝ) : ℂ)) =ᶠ[𝓝 (Zi (Z0 + (r : ℂ) * y))] fun _ => 0 :=
        (hbe0 y hy).mono fun x hx => by simp [hx]
      rw [fibreData_phaseDifferential, phaseForm_six_eq_fderiv_cuspDepth, h0.fderiv_eq]; simp
  · intro σ _ ξ hξ
    have hξ1 : |ξ.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm ξ) (mem_ball_zero_iff.1 hξ)
    have hfun : (fun y : ℂ => neckChartDensity c0 i (σ, y)) =
        fun y => twoLogCosecantProfile (P.collarLength B)⁻¹ (a + -(a * e) * y.re) + (2 * Real.log a + c0) := by
      funext y; exact hNG σ y
    set w := a + -(a * e) * ξ.re with hw
    have hey : |e * ξ.re| ≤ 1 / 8 := by
      rw [abs_mul, hea]; nlinarith [abs_nonneg ξ.re]
    have hwe : w = a * (1 - e * ξ.re) := by rw [hw]; ring
    have hw0 : 0 < w := by
      have := le_abs_self (e * ξ.re); rw [hwe]; apply mul_pos ha0; linarith
    have hw1 : w ≤ 9 / 8 * a := by
      have := neg_abs_le (e * ξ.re); rw [hwe]; nlinarith
    have hτ0 : 0 ≤ (P.collarLength B)⁻¹ := inv_nonneg.2 hAB.le
    have hτw : (P.collarLength B)⁻¹ * w < 1 := by
      rw [inv_mul_lt_iff₀ hAB]; linarith
    have hlc : IsSmoothNear (twoLogCosecantProfile (P.collarLength B)⁻¹) (a + -(a * e) * ξ.re) :=
      isSmoothNear_twoLogCosecantProfile hw0 (by rw [abs_of_nonneg (mul_nonneg hτ0 hw0.le)]; exact hτw)
    have hu : ContDiff ℝ ∞ fun y : ℂ => a + -(a * e) * y.re :=
      contDiff_const.add (contDiff_const.mul reCLM.contDiff)
    have hsm1 : IsSmoothNear (fun y : ℂ => twoLogCosecantProfile (P.collarLength B)⁻¹ (a + -(a * e) * y.re)) ξ :=
      isSmoothNear_comp (u := fun y : ℂ => a + -(a * e) * y.re) hlc hu
    have hsm : IsSmoothNear (fun y : ℂ => neckChartDensity c0 i (σ, y)) ξ := by
      rw [hfun]; filter_upwards [hsm1] with y hy; exact hy.add contDiffAt_const
    refine ⟨fun y => neckChartDensity c0 i (σ, y), hsm, Filter.Eventually.of_forall fun _ => rfl, ?_⟩
    show C⁻¹ ≤ Laplacian.laplacian (fun y : ℂ => neckChartDensity c0 i (σ, y)) ξ
    have L := (Fact.out : TraceSecondDerivRules)
    rw [(Fact.out : CarriesHolomorphicallySpec).traceIteratedFDeriv_eq_traceSecondDeriv, hfun,
      (L.traceSecondDeriv_add_sub hsm1 (isSmoothNear_of_contDiff contDiff_const ξ)).1, L.traceSecondDeriv_const, add_zero,
      traceSecondDeriv_comp_affine_re (twoLogCosecantProfile (P.collarLength B)⁻¹) a (-(a * e)) ξ hlc]
    have hd2 := ((Fact.out : TwoLogCosecantProfileProperties).deriv_deriv_eq_two_mul_exp _ _ hτ0 hw0 hτw).2
    have hβ : (-(a * e)) ^ 2 = a ^ 2 * sc ^ 2 := by
      have : e ^ 2 = sc ^ 2 := by rw [← sq_abs, hea]
      rw [neg_sq, mul_pow, this]
    rw [hβ]
    have hCinv : C⁻¹ ≤ 32 * sc ^ 2 / 25 := by
      have : CL⁻¹ = 32 * sc ^ 2 / 25 := by rw [hCL]; field_simp
      rw [← this]; exact inv_anti₀ (by positivity) hCL'
    have hw2 : w ^ 2 ≤ 81 / 64 * a ^ 2 := by nlinarith
    have h2w : 2 / w ^ 2 * (a ^ 2 * sc ^ 2) ≥ 32 * sc ^ 2 / 25 := by
      rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg sc, sq_nonneg a]
    have : 2 / w ^ 2 * (a ^ 2 * sc ^ 2) ≤ deriv (deriv (twoLogCosecantProfile (P.collarLength B)⁻¹)) w * (a ^ 2 * sc ^ 2) :=
      mul_le_mul_of_nonneg_right hd2 (by positivity)
    linarith
  · intro σ _ ξ hξ
    refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [hball ξ hξ] with y hy
    simp [hbeψ y hy]
  · constructor
    · apply jetBoundedOn_of_eventuallyEq_zero (by linarith)
      intro ξ hξ
      filter_upwards [hball ξ hξ] with y hy
      simp [hbeψ y hy, hbx0]
    · intro ξ hξ
      have : (fun ξ => Real.log (P.constants.lengthOffset + P.cuspDepthOfData (Zi (Z0 + (r : ℂ) * ξ)))) =ᶠ[𝓝 ξ] fun _ => Real.log P.constants.lengthOffset := by
        filter_upwards [hball ξ hξ] with y hy; simp [hbeψ y hy]
      rw [this.fderiv_eq]; simp
  · intro ξ
    have hr2 : 2 * r < P.baseModulus / 2 + B := by
      have : r ≤ a / 8 := by rw [hr']; nlinarith
      linarith
    obtain ⟨T, hT, hT'⟩ := exists_finset_card_le_of_preimage_latticePoint P hP hB Zi hR Z0 hr hr2 ξ
    refine ⟨T, ?_, hT'⟩
    have hpi : r / π ≤ r := div_le_self hr.le (by linarith [Real.pi_gt_three])
    have : r ≤ a / 8 := by rw [hr']; nlinarith
    have : a ≤ C * a := le_mul_of_one_le_left ha0.le hC1
    linarith

end MonopoleEquations.EndRegionCharts
