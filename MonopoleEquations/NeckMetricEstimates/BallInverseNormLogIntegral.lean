import MonopoleEquations.NeckMetricEstimates.InverseLogSquareIntegral
open scoped ENNReal
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace LogCuspIntegral

theorem lintegral_ball_one_div_norm_sq_mul_log_sq (r : ℝ) (hr : 0 < r) (hr1 : r < 1) :
    ∫⁻ z in Metric.ball (0 : ℂ) r, ENNReal.ofReal (1 / (‖z‖ ^ 2 * Real.log ‖z‖ ^ 2)) =
    ENNReal.ofReal (2 * Real.pi / -Real.log r) := by
  set k : ℝ → ℝ≥0∞ := (Iio r).indicator fun ρ => ENNReal.ofReal (1 / (ρ * Real.log ρ ^ 2)) with hk
  rw [← lintegral_indicator Metric.isOpen_ball.measurableSet, ← Complex.lintegral_comp_polarCoord_symm]
  have hpt : EqOn (fun p : ℝ × ℝ => ENNReal.ofReal p.1 • (Metric.ball (0 : ℂ) r).indicator (fun z => ENNReal.ofReal (1 / (‖z‖ ^ 2 * Real.log ‖z‖ ^ 2)))
      (Complex.polarCoord.symm p)) (fun p => k p.1 * (fun _ : ℝ => (1 : ℝ≥0∞)) p.2) polarCoord.target := by
    rintro ⟨ρ, θ⟩ hp
    rw [polarCoord_target] at hp
    have hρ : 0 < ρ := hp.1
    have hn : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hρ]
    simp only [mul_one, hk, smul_eq_mul]
    by_cases h : ρ < r
    · have hm : Complex.polarCoord.symm (ρ, θ) ∈ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right, hn]; exact h
      rw [indicator_of_mem hm, indicator_of_mem (show ρ ∈ Iio r from h)]
      simp only [hn]
      have hl : Real.log ρ ≠ 0 := (Real.log_neg hρ (h.trans hr1)).ne
      rw [← ENNReal.ofReal_mul hρ.le]
      congr 1
      field_simp
    · have hm : Complex.polarCoord.symm (ρ, θ) ∉ Metric.ball (0 : ℂ) r := by
        rw [Metric.mem_ball, dist_zero_right, hn]; exact h
      rw [indicator_of_notMem hm, indicator_of_notMem (show ρ ∉ Iio r from h), mul_zero]
  have hkm : Measurable k := by
    rw [hk]
    refine Measurable.indicator ?_ measurableSet_Iio
    fun_prop
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hpt, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul hkm.aemeasurable aemeasurable_const, lintegral_const, Measure.restrict_apply_univ,
    Real.volume_Ioo, hk, setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio, lintegral_Ioo_one_div_mul_log_sq r hr hr1, one_mul,
    ← ENNReal.ofReal_mul]
  · congr 1
    have hl : Real.log r ≠ 0 := (Real.log_neg hr hr1).ne
    field_simp
    ring
  · have := Real.log_neg hr hr1
    exact div_nonneg_of_nonpos (by norm_num) this.le

end LogCuspIntegral
end MonopoleEquations
