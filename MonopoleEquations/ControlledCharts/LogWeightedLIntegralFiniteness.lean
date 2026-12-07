import MonopoleEquations.ControlledCharts.GluedFrameCarrying
open scoped Topology Real ENNReal
open Set Metric Filter MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace PotentialUpperBound

theorem lintegral_Ioi_inv_mul_log_sq_lt_top (R : ℝ) (hR : 1 < R) : ∫⁻ ρ in Ioi R, ENNReal.ofReal (1 / (ρ * Real.log ρ ^ 2)) < ⊤ := by
  have hint : IntegrableOn (fun ρ : ℝ => 1 / (ρ * Real.log ρ ^ 2)) (Ioi R) := by
    refine integrableOn_Ioi_deriv_of_nonneg' (g := fun ρ => -(Real.log ρ)⁻¹) (l := 0) ?_ ?_ ?_
    · intro x hx
      have hx0 : 0 < x := by linarith [hx.out]
      have hl : Real.log x ≠ 0 := (Real.log_pos (by linarith [hx.out])).ne'
      have h := ((Real.hasDerivAt_log hx0.ne').inv hl).neg
      refine h.congr_deriv ?_
      field_simp
    · intro x hx
      have hx0 : 0 < x := by linarith [hx.out]
      positivity
    · have := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).neg
      simpa using this
  exact hint.lintegral_lt_top

theorem lintegral_norm_gt_inv_sq_mul_log_sq_lt_top (R : ℝ) (hR : 1 < R) :
    ∫⁻ z : ℂ in {z | R < ‖z‖}, ENNReal.ofReal (1 / (‖z‖ ^ 2 * Real.log ‖z‖ ^ 2)) < ⊤ := by
  have hS : MeasurableSet {z : ℂ | R < ‖z‖} := measurableSet_lt measurable_const measurable_norm
  set k : ℝ → ℝ≥0∞ := (Ioi R).indicator fun ρ => ENNReal.ofReal (1 / (ρ * Real.log ρ ^ 2)) with hk
  rw [← lintegral_indicator hS, ← Complex.lintegral_comp_polarCoord_symm]
  have hpt : EqOn (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • {z : ℂ | R < ‖z‖}.indicator
      (fun z => ENNReal.ofReal (1 / (‖z‖ ^ 2 * Real.log ‖z‖ ^ 2))) (Complex.polarCoord.symm p))
      (fun p => k p.1 * (fun _ : ℝ => (1 : ℝ≥0∞)) p.2) polarCoord.target := by
    rintro ⟨ρ, θ⟩ hp
    rw [polarCoord_target] at hp
    have hρ : 0 < ρ := hp.1
    have hn : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hρ]
    simp only [mul_one, hk, smul_eq_mul]
    by_cases h : R < ρ
    · have hm : Complex.polarCoord.symm (ρ, θ) ∈ {z : ℂ | R < ‖z‖} := by
        rw [mem_ofPred_eq, hn]; exact h
      rw [indicator_of_mem hm, indicator_of_mem (show ρ ∈ Ioi R from h)]
      simp only [hn]
      have hl : Real.log ρ ≠ 0 := (Real.log_pos (hR.trans h)).ne'
      rw [← ENNReal.ofReal_mul hρ.le]
      congr 1
      field_simp
    · have hm : Complex.polarCoord.symm (ρ, θ) ∉ {z : ℂ | R < ‖z‖} := by
        rw [mem_ofPred_eq, hn]; exact h
      rw [indicator_of_notMem hm, indicator_of_notMem (show ρ ∉ Ioi R from h), mul_zero]
  have hkm : Measurable k := by
    rw [hk]
    refine Measurable.indicator ?_ measurableSet_Ioi
    fun_prop
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpt, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hkm.aemeasurable aemeasurable_const, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioo, hk, setLIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
    max_eq_left (by linarith : (0:ℝ) ≤ R)]
  exact ENNReal.mul_lt_top (lintegral_Ioi_inv_mul_log_sq_lt_top R hR) (ENNReal.mul_lt_top ENNReal.one_lt_top ENNReal.ofReal_lt_top)

theorem lintegral_ball_one_eq_ball_zero (ρ : ℝ) :
    ∫⁻ w : ℂ in ball 1 ρ, ENNReal.ofReal (1 / (‖w - 1‖ ^ 2 * Real.log ‖w - 1‖ ^ 2)) =
      ∫⁻ z : ℂ in ball 0 ρ, ENNReal.ofReal (1 / (‖z‖ ^ 2 * Real.log ‖z‖ ^ 2)) := by
  rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
  conv_rhs => rw [← lintegral_sub_right_eq_self _ (1 : ℂ)]
  congr 1
  funext w
  simp only [indicator, mem_ball, dist_eq_norm, sub_zero]

theorem lintegral_indicator_const_mul_lt_top (C : ℝ) (hC : 0 ≤ C) (S : Set ℂ) (hS : MeasurableSet S) (g : ℂ → ℝ)
    (h : ∫⁻ w in S, ENNReal.ofReal (g w) < ⊤) :
    ∫⁻ w, S.indicator (fun w => ENNReal.ofReal (C * g w)) w < ⊤ := by
  rw [lintegral_indicator hS]
  simp_rw [ENNReal.ofReal_mul hC]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

theorem le_add_add_add_each (a b c d : ℝ≥0∞) : a ≤ a + b + c + d ∧ b ≤ a + b + c + d ∧ c ≤ a + b + c + d ∧ d ≤ a + b + c + d :=
  ⟨le_add_right (le_add_right (le_add_right le_rfl)), le_add_right (le_add_right (le_add_left le_rfl)),
    le_add_right (le_add_left le_rfl), le_add_left le_rfl⟩

end PotentialUpperBound
end MonopoleEquations
