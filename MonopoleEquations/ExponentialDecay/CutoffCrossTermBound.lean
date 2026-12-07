import MonopoleEquations.ExponentialDecay.LogCutoffCurrentIntegrals
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace LogarithmicCutoffEstimates
open PlanarFieldEquations

theorem exists_abs_le_of_norm_le_one {f : ℂ → ℝ} (hf : Continuous f) : ∃ B, 0 ≤ B ∧ ∀ z : ℂ, ‖z‖ ≤ 1 → |f z| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun z hz => ?_⟩
  have := hB z (mem_closedBall_zero_iff.2 hz)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

theorem continuous_derivAlongReal_derivAlongImag {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (derivAlongReal f) ∧ Continuous (derivAlongImag f) :=
  ⟨(hf.continuous_fderiv (by simp)).clm_apply continuous_const,
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const⟩

theorem exists_abs_cutoffCrossTerm_le_annulusInvSqIndicator [Fact InterpolatedMetricFamilyProperties] {t₀ t' τ C R : ℝ} {c : ℂ → FieldSpace} (h : SeedAsymptoticSolution t₀ t' τ c R C) :
    ∃ A, 0 ≤ A ∧ ∀ L, 1 ≤ L → ∀ z ∈ puncturedPlane,
      |cutoffCrossTerm t₀ t' τ c L z + spinorNormSq c z * warpProductCutoffTerm τ L z| ≤
        annulusInvSqIndicator L (A * (Real.exp (-L / 3) + Real.exp (-L) + 1 / L ^ 2)) ‖z‖ := by
  obtain ⟨-, hP, hQ, -, -⟩ := warpedMetric_isSmoothPositiveOn_and_eq_cosh h.param_mem_Icc
  have hW := contDiff_fiberWarpProduct h.param_mem_Icc
  obtain ⟨Bs, hBs0, hBs⟩ := exists_abs_smoothTransitionDeriv_le
  obtain ⟨K, hK0, hK⟩ := exists_abs_couplingWeightedInner_le (doubletCouplings t₀ t')
  obtain ⟨BP, hBP0, hBP⟩ := exists_abs_le_of_norm_le_one hP.continuous
  obtain ⟨BQ, hBQ0, hBQ⟩ := exists_abs_le_of_norm_le_one hQ.continuous
  obtain ⟨BW, hBW0, hBW⟩ := exists_abs_le_of_norm_le_one hW.continuous
  obtain ⟨BD1, hBD10, hBD1⟩ := exists_abs_le_of_norm_le_one (continuous_derivAlongReal_derivAlongImag hQ).2
  obtain ⟨BD2, hBD20, hBD2⟩ := exists_abs_le_of_norm_le_one (continuous_derivAlongReal_derivAlongImag hQ).1
  obtain ⟨BW1, hBW10, hBW1⟩ := exists_abs_le_of_norm_le_one (continuous_derivAlongReal_derivAlongImag hW).1
  obtain ⟨BW2, hBW20, hBW2⟩ := exists_abs_le_of_norm_le_one (continuous_derivAlongReal_derivAlongImag hW).2
  obtain ⟨BX, hBX0, hBX⟩ := exists_abs_le_of_norm_le_one contDiff_seedCurrentRe.continuous
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (h.norm_le_of_norm_le_one 1 (mem_puncturedPlane.2 one_ne_zero) (by simp)).1
  set A1 := Bs * (4 * (K * (BP * C) * ((BQ + BD1 + BD2) * C)))
  set A2 := Bs * BX + C ^ 2 * (Bs * BW1 + Bs * BW2)
  set A3 := C ^ 2 * (BW * Bs)
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  have hA3 : 0 ≤ A3 := by positivity
  refine ⟨A1 + A2 + A3, by positivity, fun L hL z hz => ?_⟩
  have hL0 : 0 < L := by linarith
  have hz0 := mem_puncturedPlane.1 hz
  set r := ‖z‖ with hrdef
  have hr : 0 < r := norm_pos_iff.2 hz0
  by_cases hin : r ∈ Set.Icc (Real.exp (-2 * L)) (Real.exp (-L))
  swap
  · have hout : r < Real.exp (-2 * L) ∨ Real.exp (-L) < r := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hin; exact hin
    obtain ⟨hk, hl⟩ := logCutoffGradFactor_eq_zero_off_annulus hL0 hout
    rw [annulusInvSqIndicator, Set.indicator_of_notMem hin]
    simp [cutoffCrossTerm, warpProductCutoffTerm, logCutoffGradRe, logCutoffGradIm, hk, hl]
  rw [annulusInvSqIndicator, Set.indicator_of_mem hin]
  have hre : r ≤ Real.exp (-L) := hin.2
  have hr1 : r ≤ 1 := hre.trans (by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith))
  set u := r ^ (1 / 3 : ℝ)
  have hu : r ≤ u := by
    have := Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
    simpa [u] using this
  have hu' : u ≤ Real.exp (-L / 3) := by
    have := Real.rpow_le_rpow hr.le hre (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← Real.exp_mul] at this
    simpa [u, div_eq_mul_inv] using this
  obtain ⟨tph, ta1, ta3, tD⟩ := h.norm_le_of_norm_le_one z hz hr1
  have habs_re : |z.re| ≤ r := Complex.abs_re_le_norm z
  have habs_im : |z.im| ≤ r := Complex.abs_im_le_norm z
  have hnq : reImNormSq z = r ^ 2 := reImNormSq_eq z
  have hκ : |logCutoffGradFactor L z| * r ^ 2 ≤ Bs := by
    rw [logCutoffGradFactor, hnq, abs_div, abs_of_pos (by positivity : 0 < L * r ^ 2)]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (hBs (logRadialCoord L z)).1 (sq_nonneg r),
      mul_nonneg (mul_nonneg hBs0 (sub_nonneg.2 hL)) (sq_nonneg r)]
  have hlam : |logCutoffSecondDerivTerm L z| * r ^ 2 ≤ Bs / L ^ 2 := by
    rw [logCutoffSecondDerivTerm, hnq, abs_div, abs_of_pos (by positivity : 0 < L ^ 2 * r ^ 2)]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (hBs (logRadialCoord L z)).2 (by positivity : (0 : ℝ) ≤ L ^ 2 * r ^ 2)]
  set aD := weightedFirstFiberPotential (warpedMetric τ) c z
  set V := (warpedMetric τ).secondFiberWarp z • adjointCovDerivAngular (warpedMetric τ) c (secondFiberPotential c) z + (z.re * derivAlongImag (warpedMetric τ).secondFiberWarp z - z.im * derivAlongReal (warpedMetric τ).secondFiberWarp z) • secondFiberPotential c z
  have haD : ‖aD‖ ≤ BP * C := by
    simp only [aD, weightedFirstFiberPotential, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hBP z hr1) ta1 (norm_nonneg _) hBP0
  have hco : |z.re * derivAlongImag (warpedMetric τ).secondFiberWarp z - z.im * derivAlongReal (warpedMetric τ).secondFiberWarp z| ≤ r * BD1 + r * BD2 := by
    calc _ ≤ |z.re * derivAlongImag (warpedMetric τ).secondFiberWarp z| + |z.im * derivAlongReal (warpedMetric τ).secondFiberWarp z| := abs_sub _ _
      _ = |z.re| * |derivAlongImag (warpedMetric τ).secondFiberWarp z| + |z.im| * |derivAlongReal (warpedMetric τ).secondFiberWarp z| := by rw [abs_mul, abs_mul]
      _ ≤ r * BD1 + r * BD2 := add_le_add (mul_le_mul habs_re (hBD1 z hr1) (abs_nonneg _) hr.le)
          (mul_le_mul habs_im (hBD2 z hr1) (abs_nonneg _) hr.le)
  have hV : ‖V‖ ≤ (BQ + BD1 + BD2) * C * u := by
    have h1 : ‖V‖ ≤ BQ * (C * u) + (r * BD1 + r * BD2) * C := by
      calc ‖V‖ ≤ ‖(warpedMetric τ).secondFiberWarp z • adjointCovDerivAngular (warpedMetric τ) c (secondFiberPotential c) z‖ +
            ‖(z.re * derivAlongImag (warpedMetric τ).secondFiberWarp z - z.im * derivAlongReal (warpedMetric τ).secondFiberWarp z) • secondFiberPotential c z‖ := norm_add_le _ _
        _ = |(warpedMetric τ).secondFiberWarp z| * ‖adjointCovDerivAngular (warpedMetric τ) c (secondFiberPotential c) z‖ +
            |z.re * derivAlongImag (warpedMetric τ).secondFiberWarp z - z.im * derivAlongReal (warpedMetric τ).secondFiberWarp z| * ‖secondFiberPotential c z‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ BQ * (C * u) + (r * BD1 + r * BD2) * C :=
          add_le_add (mul_le_mul (hBQ z hr1) tD (norm_nonneg _) hBQ0)
            (mul_le_mul hco ta3 (norm_nonneg _) (by positivity))
    have h2 := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (BD1 + BD2) * C)
    nlinarith
  have hipt : |couplingWeightedInner (doubletCouplings t₀ t') aD V| ≤ K * (BP * C) * ((BQ + BD1 + BD2) * C * u) := by
    refine (hK aD V).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left haD hK0) hV (norm_nonneg _) (by positivity)
  have hT1 : |cutoffCrossTerm t₀ t' τ c L z| * r ^ 2 ≤ A1 * u + Bs * BX * r := by
    have e1 : |cutoffCrossTerm t₀ t' τ c L z| ≤ |logCutoffGradFactor L z| * (4 * |couplingWeightedInner (doubletCouplings t₀ t') aD V|) + |logCutoffGradFactor L z| * (|z.re| * |seedCurrentRe z|) := by
      simp only [cutoffCrossTerm, logCutoffGradRe]
      calc _ ≤ |logCutoffGradFactor L z * (4 * couplingWeightedInner (doubletCouplings t₀ t') aD V)| + |logCutoffGradFactor L z * z.re * seedCurrentRe z| := abs_sub _ _
        _ = _ := by rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; ring
    have e2 : |z.re| * |seedCurrentRe z| ≤ r * BX := mul_le_mul habs_re (hBX z hr1) (abs_nonneg _) hr.le
    have e3 : 4 * |couplingWeightedInner (doubletCouplings t₀ t') aD V| ≤ 4 * (K * (BP * C) * ((BQ + BD1 + BD2) * C * u)) := by linarith
    calc |cutoffCrossTerm t₀ t' τ c L z| * r ^ 2 ≤ (|logCutoffGradFactor L z| * (4 * |couplingWeightedInner (doubletCouplings t₀ t') aD V|) + |logCutoffGradFactor L z| * (|z.re| * |seedCurrentRe z|)) * r ^ 2 :=
          mul_le_mul_of_nonneg_right e1 (sq_nonneg r)
      _ = (|logCutoffGradFactor L z| * r ^ 2) * (4 * |couplingWeightedInner (doubletCouplings t₀ t') aD V|) +
          (|logCutoffGradFactor L z| * r ^ 2) * (|z.re| * |seedCurrentRe z|) := by ring
      _ ≤ Bs * (4 * (K * (BP * C) * ((BQ + BD1 + BD2) * C * u))) + Bs * (r * BX) :=
          add_le_add (mul_le_mul hκ e3 (by positivity) hBs0) (mul_le_mul hκ e2 (by positivity) hBs0)
      _ = A1 * u + Bs * BX * r := by simp only [A1]; ring
  have hU0 : 0 ≤ spinorNormSq c z := by simp only [spinorNormSq]; positivity
  have hU : spinorNormSq c z ≤ C ^ 2 := by
    simp only [spinorNormSq]; exact pow_le_pow_left₀ (norm_nonneg _) tph 2
  have hD : |warpProductCutoffTerm τ L z| * r ^ 2 ≤ Bs * BW1 * r + Bs * BW2 * r + BW * (Bs / L ^ 2) := by
    have e1 : |warpProductCutoffTerm τ L z| ≤ |logCutoffGradFactor L z| * (|z.re| * |derivAlongReal (warpedMetric τ).fiberWarpProduct z|) + |logCutoffGradFactor L z| * (|z.im| * |derivAlongImag (warpedMetric τ).fiberWarpProduct z|) +
        |(warpedMetric τ).fiberWarpProduct z| * |logCutoffSecondDerivTerm L z| := by
      simp only [warpProductCutoffTerm, logCutoffGradRe, logCutoffGradIm]
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (le_of_eq ?_)) (le_of_eq ?_))
      · rw [abs_mul, abs_mul, abs_mul, abs_mul]; ring
      · rw [abs_mul]
    have f1 : |z.re| * |derivAlongReal (warpedMetric τ).fiberWarpProduct z| ≤ r * BW1 := mul_le_mul habs_re (hBW1 z hr1) (abs_nonneg _) hr.le
    have f2 : |z.im| * |derivAlongImag (warpedMetric τ).fiberWarpProduct z| ≤ r * BW2 := mul_le_mul habs_im (hBW2 z hr1) (abs_nonneg _) hr.le
    calc |warpProductCutoffTerm τ L z| * r ^ 2 ≤ (|logCutoffGradFactor L z| * (|z.re| * |derivAlongReal (warpedMetric τ).fiberWarpProduct z|) + |logCutoffGradFactor L z| * (|z.im| * |derivAlongImag (warpedMetric τ).fiberWarpProduct z|) +
        |(warpedMetric τ).fiberWarpProduct z| * |logCutoffSecondDerivTerm L z|) * r ^ 2 := mul_le_mul_of_nonneg_right e1 (sq_nonneg r)
      _ = (|logCutoffGradFactor L z| * r ^ 2) * (|z.re| * |derivAlongReal (warpedMetric τ).fiberWarpProduct z|) +
          (|logCutoffGradFactor L z| * r ^ 2) * (|z.im| * |derivAlongImag (warpedMetric τ).fiberWarpProduct z|) + |(warpedMetric τ).fiberWarpProduct z| * (|logCutoffSecondDerivTerm L z| * r ^ 2) := by ring
      _ ≤ Bs * (r * BW1) + Bs * (r * BW2) + BW * (Bs / L ^ 2) :=
          add_le_add (add_le_add (mul_le_mul hκ f1 (by positivity) hBs0) (mul_le_mul hκ f2 (by positivity) hBs0))
            (mul_le_mul (hBW z hr1) hlam (by positivity) hBW0)
      _ = _ := by ring
  have hUD : |spinorNormSq c z * warpProductCutoffTerm τ L z| * r ^ 2 ≤ C ^ 2 * (Bs * BW1 * r + Bs * BW2 * r + BW * (Bs / L ^ 2)) := by
    rw [abs_mul, abs_of_nonneg hU0, mul_assoc]
    exact mul_le_mul hU hD (by positivity) (by positivity)
  have hsum : |cutoffCrossTerm t₀ t' τ c L z + spinorNormSq c z * warpProductCutoffTerm τ L z| * r ^ 2 ≤
      (A1 + A2 + A3) * (Real.exp (-L / 3) + Real.exp (-L) + 1 / L ^ 2) := by
    have g1 := mul_le_mul_of_nonneg_right (abs_add_le (cutoffCrossTerm t₀ t' τ c L z) (spinorNormSq c z * warpProductCutoffTerm τ L z))
      (sq_nonneg r)
    have e1 := Real.exp_pos (-L / 3)
    have e2 := Real.exp_pos (-L)
    have hl : 0 ≤ 1 / L ^ 2 := by positivity
    have k1 := mul_le_mul_of_nonneg_left hu' hA1
    have k2 := mul_le_mul_of_nonneg_left hre (by positivity : 0 ≤ A2)
    have k3 : C ^ 2 * (BW * (Bs / L ^ 2)) = A3 * (1 / L ^ 2) := by simp only [A3]; ring
    have k4 : Bs * BX * r + C ^ 2 * (Bs * BW1 * r + Bs * BW2 * r) = A2 * r := by simp only [A2]; ring
    linarith [mul_nonneg hA1 e2.le, mul_nonneg hA1 hl, mul_nonneg hA2 e1.le, mul_nonneg hA2 hl,
      mul_nonneg hA3 e1.le, mul_nonneg hA3 e2.le]
  rw [le_div_iff₀ (by positivity)]
  exact hsum

end LogarithmicCutoffEstimates
end MonopoleEquations
