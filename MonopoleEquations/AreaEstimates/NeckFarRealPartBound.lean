import MonopoleEquations.AreaEstimates.NeckCuspDensityIntegral
open scoped Topology Real ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.NeckAreaBound
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem abs_re_le_and_abs_im_le_of_mem_fundamentalRectangle {l : ℝ} (hl : 0 < l) {W : ℂ} (hW : W ∈ fundamentalRectangle l) : |W.re| ≤ l / 2 ∧ |W.im| ≤ π := by
  obtain ⟨h1, h2⟩ := hW
  have e1 := abs_sub_round (W.re / l)
  have e2 := abs_sub_round (W.im / (2 * π))
  rw [show round (W.re / l) = 0 from h1] at e1
  rw [show round (W.im / (2 * π)) = 0 from h2] at e2
  simp only [Int.cast_zero, sub_zero, abs_div, abs_of_pos hl] at e1
  simp only [Int.cast_zero, sub_zero, abs_div, abs_of_pos Real.two_pi_pos] at e2
  rw [div_le_iff₀ hl] at e1
  rw [div_le_iff₀ Real.two_pi_pos] at e2
  constructor <;> linarith

theorem one_div_sq_add_one_div_sq_le {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) : 1 / a ^ 2 + 1 / b ^ 2 ≤ 2 / m ^ 2 := by
  have h1 : 1 / a ^ 2 ≤ 1 / m ^ 2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hm.le ha 2)
  have h2 : 1 / b ^ 2 ≤ 1 / m ^ 2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hm.le hb 2)
  have : 2 / m ^ 2 = 1 / m ^ 2 + 1 / m ^ 2 := by ring
  linarith

theorem constants_bounds_of_standardHypotheses {P : LengthIndependentData} (hs : P.StandardHypotheses) : 0 < P.constants.terminalDepth ∧ 1 ≤ P.constants.lengthOffset ∧ 100 * (P.constants.terminalDepth + P.constants.lengthOffset) ≤ P.baseModulus := by
  have h := hs.isAdmissible
  exact ⟨by linarith [h.twenty_le_initialDepth, h.initialDepth_add_two_le_terminalDepth], h.one_le_lengthOffset, h.hundred_mul_terminalDepth_add_lengthOffset_le⟩

theorem exp_initialDensity_le_div_re_sq {P : LengthIndependentData} (hP : ProfileFunctionProperties) (hs : P.StandardHypotheses) {l t : ℝ} (hl : P.baseModulus ≤ l) {W : ℂ}
    (hW : W ∈ fundamentalRectangle l ∩ offPunctures l ∩ {W | P.constants.terminalDepth + 1 ≤ 2 * |W.re|}) :
    Real.exp (initialDensity P.constants l t W) ≤ π ^ 2 * P.constants.lengthOffset ^ 2 / 8 / W.re ^ 2 := by
  obtain ⟨hs3, hA, hl0⟩ := constants_bounds_of_standardHypotheses hs
  have hl' : 100 * (P.constants.terminalDepth + P.constants.lengthOffset) ≤ l := le_trans hl0 hl
  have hlp : 0 < l := by linarith
  have hl2 : P.baseModulus / 2 < l := by linarith
  obtain ⟨⟨hF, -⟩, hre⟩ := hW
  have hre : P.constants.terminalDepth + 1 ≤ 2 * |W.re| := hre
  obtain ⟨hb, -⟩ := abs_re_le_and_abs_im_le_of_mem_fundamentalRectangle hlp hF
  have hA0 : (0 : ℝ) < P.constants.lengthOffset := by linarith
  rcases le_or_gt 0 W.re with h0 | h0
  · rw [abs_of_nonneg h0] at hre hb
    have hu : 0 < W.re := by linarith
    rw [hs.initialDensityProperties.initialDensity_eq_neckProfile_of_re l t hl2 W (by linarith) (by linarith)]
    have h1 := exp_selfInteractionTerm_add_farInteractionTerm_le hP (l := l) hA0 (by linarith : 0 < 2 * W.re) (by linarith)
    have h2 := one_div_sq_add_one_div_sq_le (by linarith : 0 < 2 * W.re) (le_refl _) (by linarith : 2 * W.re ≤ 2 * l - 2 * W.re)
    calc _ ≤ _ := h1
      _ ≤ π ^ 2 * P.constants.lengthOffset ^ 2 / 4 * (2 / (2 * W.re) ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by field_simp; ring
  · rw [abs_of_neg h0] at hre hb
    rw [← hs.initialDensityProperties.initialDensity_add_latticePoint l t hl2 W 1 0]
    have hre1 : (W + rectangularLatticePoint l 1 0).re = W.re + l := by simp [rectangularLatticePoint]
    rw [hs.initialDensityProperties.initialDensity_eq_neckProfile_of_re l t hl2 _ (by rw [hre1]; linarith) (by rw [hre1]; linarith), hre1]
    have h1 := exp_selfInteractionTerm_add_farInteractionTerm_le hP (l := l) hA0 (by linarith : 0 < 2 * (W.re + l)) (by linarith)
    have h2 := one_div_sq_add_one_div_sq_le (by linarith : 0 < -2 * W.re) (by linarith : -2 * W.re ≤ 2 * (W.re + l))
      (by linarith : -2 * W.re ≤ 2 * l - 2 * (W.re + l))
    calc _ ≤ _ := h1
      _ ≤ π ^ 2 * P.constants.lengthOffset ^ 2 / 4 * (2 / (-2 * W.re) ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by field_simp; ring

theorem initialAreaBoundFarRe_of_standardHypotheses {P : LengthIndependentData} (hP : ProfileFunctionProperties) (hPI : LIntegralProductFormulas) (hs : P.StandardHypotheses) : P.InitialAreaBoundFarRe := by
  obtain ⟨hs3, hA, hl0⟩ := constants_bounds_of_standardHypotheses hs
  set a := (P.constants.terminalDepth + 1) / 2 with ha_def
  have ha : 0 < a := by linarith
  set K := π ^ 2 * P.constants.lengthOffset ^ 2 / 8 with hK_def
  have hK0 : 0 ≤ K := by positivity
  have hKa : 0 ≤ K * (1 / a) := mul_nonneg hK0 (div_pos one_pos ha).le
  refine ⟨(K * (1 / a) + K * (1 / a)) * (π - -π), fun t l ht hl => ?_⟩
  set gp : ℝ → ℝ≥0∞ := (Ici a).indicator (fun x => ENNReal.ofReal (K / x ^ 2)) with hgp_def
  have hgp : Measurable gp :=
    (Measurable.ennreal_ofReal (measurable_const.div (measurable_id.pow_const 2))).indicator measurableSet_Ici
  set g : ℝ → ℝ≥0∞ := fun x => gp x + gp (-x) with hg_def
  have hg : Measurable g := hgp.add (hgp.comp measurable_neg)
  set h : ℝ → ℝ≥0∞ := (Icc (-π) π).indicator 1 with hh_def
  have hh : Measurable h := measurable_one.indicator measurableSet_Icc
  have hG : Measurable fun W : ℂ => g W.re * h W.im := (hg.comp Complex.measurable_re).mul (hh.comp Complex.measurable_im)
  have hpt : ∀ W ∈ fundamentalRectangle l ∩ offPunctures l ∩ {W | P.constants.terminalDepth + 1 ≤ 2 * |W.re|},
      ENNReal.ofReal (Real.exp (initialDensity P.constants l t W)) ≤ g W.re * h W.im := by
    intro W hW
    have hlp : 0 < l := by linarith
    have hb := (abs_re_le_and_abs_im_le_of_mem_fundamentalRectangle hlp hW.1.1).2
    have hre : P.constants.terminalDepth + 1 ≤ 2 * |W.re| := hW.2
    have h1 : h W.im = 1 := by
      rw [hh_def, indicator_of_mem (by rw [mem_Icc]; exact abs_le.1 hb)]; rfl
    rw [h1, mul_one]
    refine (ENNReal.ofReal_le_ofReal (exp_initialDensity_le_div_re_sq hP hs hl hW)).trans ?_
    rcases le_or_gt 0 W.re with h0 | h0
    · rw [abs_of_nonneg h0] at hre
      have : gp W.re = ENNReal.ofReal (K / W.re ^ 2) := by
        rw [hgp_def, indicator_of_mem (by rw [mem_Ici]; linarith)]
      rw [hg_def]; dsimp only; rw [← this]; exact le_self_add
    · rw [abs_of_neg h0] at hre
      have : gp (-W.re) = ENNReal.ofReal (K / W.re ^ 2) := by
        rw [hgp_def, indicator_of_mem (by rw [mem_Ici]; linarith), neg_sq]
      rw [hg_def]; dsimp only; rw [← this]; exact le_add_self
  have hint_gp : ∫⁻ x, gp x = ENNReal.ofReal K * ENNReal.ofReal (1 / a) := by
    rw [hgp_def, lintegral_indicator measurableSet_Ici]
    rw [← hPI.lintegral_Ici_inv_sq a ha, ← lintegral_const_mul]
    · refine lintegral_congr fun x => ?_
      rw [← ENNReal.ofReal_mul hK0, mul_one_div]
    · exact (measurable_const.div (measurable_id.pow_const 2)).ennreal_ofReal
  have hint_g : ∫⁻ x, g x = ENNReal.ofReal K * ENNReal.ofReal (1 / a) + ENNReal.ofReal K * ENNReal.ofReal (1 / a) := by
    rw [hg_def, lintegral_add_left hgp, (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp hgp,
      hint_gp]
  have hint_h : ∫⁻ y, h y = ENNReal.ofReal (π - -π) := by
    rw [hh_def, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
  calc ∫⁻ W in fundamentalRectangle l ∩ offPunctures l ∩ {W | P.constants.terminalDepth + 1 ≤ 2 * |W.re|}, ENNReal.ofReal (Real.exp (initialDensity P.constants l t W))
        ≤ ∫⁻ W in fundamentalRectangle l ∩ offPunctures l ∩ {W | P.constants.terminalDepth + 1 ≤ 2 * |W.re|}, g W.re * h W.im := setLIntegral_mono hG hpt
    _ ≤ ∫⁻ W : ℂ, g W.re * h W.im := setLIntegral_le_lintegral _ _
    _ = (∫⁻ x, g x) * ∫⁻ y, h y := hPI.lintegral_re_mul_im_eq_mul g h hg hh
    _ = _ := by
      rw [hint_g, hint_h, ENNReal.ofReal_mul (add_nonneg hKa hKa), ENNReal.ofReal_add hKa hKa,
        ENNReal.ofReal_mul hK0]

end MonopoleEquations.NeckAreaBound
