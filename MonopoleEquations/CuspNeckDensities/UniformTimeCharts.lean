import MonopoleEquations.CuspNeckDensities.UniformChartLatticeReduction
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.UniformChartAssembly
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem hasUniformTimeCharts_of_charts (P : LengthIndependentData) (hs : P.StandardHypotheses) [Fact HasUniformChartSpec] [Fact SmoothDiffeoFamilyClosure] [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold]
    (hcu : P.HasCuspCharts) (hcp : P.HasCompactCharts) (h23 : P.HasInnerThickCharts) (h13 : P.HasDeepThickCharts) (hn2 : P.HasCollarNeckCharts)
    (hn1 : P.HasPunctureNeckCharts)
    (hfar : ∀ z : ℂ, |z.im| ≤ π → 1 ≤ ‖z‖ → -P.thickRadius ≤ logNorm (localCoordAtOne (exp z))) : P.HasUniformTimeCharts := by
  obtain ⟨b, Ccu, hCcu, hcu⟩ := hcu
  set b' := max b 1 with hb'
  have hb1 : (1 : ℝ) ≤ b' := le_max_right _ _
  have hbb : b ≤ b' := le_max_left _ _
  obtain ⟨Ccp, hCcp, hcp⟩ := hcp b'
  obtain ⟨C23, hC23, h23⟩ := h23
  obtain ⟨C13, hC13, h13⟩ := h13 b'
  obtain ⟨Cn2, hCn2, hn2⟩ := hn2
  obtain ⟨Cn1, hCn1, hn1⟩ := hn1
  set C := max Ccu (max Ccp (max C23 (max C13 (max Cn2 Cn1)))) with hC
  have c1 : Ccu ≤ C := by simp [C]
  have c2 : Ccp ≤ C := by simp [C]
  have c3 : C23 ≤ C := by simp [C]
  have c4 : C13 ≤ C := by simp [C]
  have c5 : Cn2 ≤ C := by simp [C]
  have c6 : Cn1 ≤ C := by simp [C]
  have hA := hs.isAdmissible.one_le_lengthOffset
  have hl := le_baseModulus_of_standardHypotheses P hs
  have ha4 := le_thickRadius_of_standardHypotheses P hs
  have hX : 0 < P.constants.lengthOffset + b' + 1 := by linarith
  refine ⟨C, min (scaleOfModulus P.constants P.baseModulus) (1 / (2 * (P.constants.lengthOffset + b' + 1))), by linarith, ?_, ?_⟩
  · apply lt_min
    · simp only [scaleOfModulus]; apply inv_pos.mpr; linarith
    · positivity
  intro t ht0 ht1 τ₀ hτ₀ x₀ hx₀ htb
  have hTm : P.InScaleRange t := ⟨ht0, ht1.trans (min_le_left _ _)⟩
  have htb' : t * (P.constants.lengthOffset + b' + 1) ≤ 1 / 2 := by
    have h := ht1.trans (min_le_right _ _)
    calc t * (P.constants.lengthOffset + b' + 1) ≤ 1 / (2 * (P.constants.lengthOffset + b' + 1)) * (P.constants.lengthOffset + b' + 1) :=
          mul_le_mul_of_nonneg_right h hX.le
      _ = 1 / 2 := by field_simp
  have hbe0 := hs.cuspDepthProperties.cuspDepth_nonneg x₀
  obtain ⟨hySf, hbey, hyre, hyim⟩ := latticeReduce_mem_and_cuspDepth_eq P hs hx₀
  set y := latticeReduce P.baseModulus x₀ with hy
  have hCA : C ≤ C * (P.constants.lengthOffset + P.cuspDepthOfData x₀) := le_mul_of_one_le_right (by linarith) (by linarith)
  have hlτ : P.baseModulus ≤ P.rampedModulus τ₀ := (hs.coordinateFamilySpec.contDiff_rampedModulus.2 τ₀).1
  suffices core : ∃ m, P.HasTimeWindowChart t C τ₀ y m ∧ (P.cuspDepthOfData x₀ = 0 ∧ m ≤ C * P.rampedModulus τ₀ ∨ m ≤ C * (P.constants.lengthOffset + P.cuspDepthOfData x₀)) by
    obtain ⟨m, hm, hm'⟩ := core
    refine ⟨m, ?_, hm'⟩
    have := hasUniformChart_add_latticePoint P hs (Dd := fun τ => P.fibreData t τ P.baseBound) (fun σ _ => ⟨σ, P.baseBound, by linarith, rfl⟩)
      (show τ₀ ∈ Icc (τ₀ - 1) (τ₀ + 1) from ⟨by linarith, by linarith⟩) (realLatticeIndex P.baseModulus x₀) (imagLatticeIndex x₀) hm
    rw [latticeReduce_add_latticePoint] at this
    exact this
  by_cases hcusp : b' ≤ P.cuspDepthOfData x₀
  · have hne : P.cuspDepthOfData x₀ ≠ 0 := by intro h; linarith
    have hy1 : ‖y‖ < 1 := lt_of_le_of_lt (hs.cuspDepthProperties.norm_latticeReduce_le_of_cuspDepth_ne_zero x₀ hx₀ hne).1 (three_mul_exp_neg_two_mul_baseModulus_lt_one P hs)
    have := hcu t hTm y hySf hy1 (by rw [hbey]; linarith) (by rw [hbey]; exact htb)
      (fun σ => (σ, P.baseBound)) τ₀ (Icc (τ₀ - 1) (τ₀ + 1)) (fun σ => ⟨le_rfl, fun _ => rfl⟩)
    refine ⟨_, hasUniformChart_of_const_le this hCcu c1, Or.inr ?_⟩
    rw [hbey]; exact mul_le_mul_of_nonneg_right c1 (by linarith)
  push Not at hcusp
  have hbyb : P.cuspDepthOfData y ≤ b' := by rw [hbey]; exact hcusp.le
  by_cases hτ : -3 ≤ τ₀
  · exact ⟨_, hasUniformChart_of_const_le (hcp t hTm htb' τ₀ ⟨hτ, hτ₀⟩ y hySf hyre hyim hbyb) hCcp c2, Or.inr (c2.trans hCA)⟩
  push Not at hτ
  have hτ' : τ₀ ≤ -3 := hτ.le
  by_cases hre : P.thickRadius ≤ |y.re|
  · have hb0 := cuspDepth_eq_zero_of_thickRadius_le_abs_re P hs hx₀ hre
    refine ⟨_, hasUniformChart_of_const_le (hn2 t hTm τ₀ hτ' y hre hyre) hCn2 c5, Or.inl ⟨hb0, ?_⟩⟩
    exact mul_le_mul_of_nonneg_right c5 (by linarith)
  push Not at hre
  by_cases hn : ‖y‖ < 1
  · by_cases hy0 : y = 0
    · have hz : ‖localCoordAtOne (exp y)‖ ≤ Real.exp (-(2 * P.baseModulus) + P.thickRadius) := by
        rw [hy0]; simp [localCoordAtOne]; positivity
      exact ⟨_, hasUniformChart_of_const_le (h13 t hTm htb' τ₀ hτ' y hySf hn hz hbyb) hC13 c4, Or.inr (c4.trans hCA)⟩
    by_cases hd1 : -P.thickRadius ≤ logNorm (localCoordAtOne (exp y))
    · exact ⟨_, hasUniformChart_of_const_le (h23 t hTm τ₀ hτ' y hre.le hyim hy0 hd1) hC23 c3, Or.inr (c3.trans hCA)⟩
    push Not at hd1
    by_cases hd2 : -logNorm (localCoordAtOne (exp y)) ≤ 2 * P.baseModulus - P.thickRadius
    · have hb0 := cuspDepth_eq_zero_of_norm_latticeReduce_lt_one P hs hx₀ hn hd1 hd2
      refine ⟨_, hasUniformChart_of_const_le (hn1 t hTm τ₀ hτ' y hn hy0 (by linarith) hd2) hCn1 c6, Or.inl ⟨hb0, ?_⟩⟩
      exact mul_le_mul_of_nonneg_right c6 (by linarith)
    push Not at hd2
    have hz : ‖localCoordAtOne (exp y)‖ ≤ Real.exp (-(2 * P.baseModulus) + P.thickRadius) := by
      by_cases h0 : localCoordAtOne (exp y) = 0
      · rw [h0]; simp; positivity
      have hpos : 0 < ‖localCoordAtOne (exp y)‖ := norm_pos_iff.mpr h0
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.mpr (by simp only [logNorm] at hd2; linarith)
    exact ⟨_, hasUniformChart_of_const_le (h13 t hTm htb' τ₀ hτ' y hySf hn hz hbyb) hC13 c4, Or.inr (c4.trans hCA)⟩
  · push Not at hn
    have hy0 : y ≠ 0 := by intro h; rw [h] at hn; simp at hn; linarith
    exact ⟨_, hasUniformChart_of_const_le (h23 t hTm τ₀ hτ' y hre.le hyim hy0 (hfar y hyim hn)) hC23 c3, Or.inr (c3.trans hCA)⟩

end MonopoleEquations.UniformChartAssembly
