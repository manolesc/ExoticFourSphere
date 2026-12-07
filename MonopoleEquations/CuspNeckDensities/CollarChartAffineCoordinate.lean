import MonopoleEquations.CuspNeckDensities.CollarChartMapProperties
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

section
variable [hM : Fact NeckRescaleProperties] [Fact NeckRescalingFamilyProperties] [Fact PunctureEstimatesHold] {P : LengthIndependentData} {τ₀ : ℝ} {x₀ : ℂ} (h : ChartHypotheses P τ₀ x₀)
include h

theorem depthCoord_pos_and_lt_chartModulus {y : ℂ} (hy : ‖y‖ ≤ 1) : 0 < depthCoord (chartPointData P τ₀ x₀ τ₀ 0) y ∧ depthCoord (chartPointData P τ₀ x₀ τ₀ 0) y < chartModulus P τ₀ := by
  have hu : 99 / 100 * chartDepth P τ₀ x₀ ≤ depthCoord (chartPointData P τ₀ x₀ τ₀ 0) y ∧ depthCoord (chartPointData P τ₀ x₀ τ₀ 0) y ≤ 101 / 100 * chartDepth P τ₀ x₀ :=
    depthCoord_bounds ⟨chartPointData P τ₀ x₀ τ₀ 0, chartPointData_isAdmissible h (by simp) (by simp)⟩ y hy
  have := chartDepth_bounds h; have := (thickRadius_bounds h).1
  constructor <;> linarith

theorem rescaledDepth_pos_and_lt_rampedModulus {σ : ℝ} (hσ : |σ - τ₀| ≤ 1) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    0 < rescaledDepth P.profile P.profileInv (chartPointData P τ₀ x₀ τ₀ 0) (σ, y) ∧ rescaledDepth P.profile P.profileInv (chartPointData P τ₀ x₀ τ₀ 0) (σ, y) < P.rampedModulus σ := by
  have hw := rampedModulus_bounds_of_abs_sub_le_one h (x₀ := x₀) hσ; have := baseModulus_le_chartModulus h; have := thickRadius_bounds h
  have hu := depthCoord_pos_and_lt_chartModulus h hy
  have e : rescaledDepth P.profile P.profileInv (chartPointData P τ₀ x₀ τ₀ 0) (σ, y) =
      neckRescale P.profile P.profileInv (chartModulus P τ₀) (P.rampedModulus σ) (depthCoord (chartPointData P τ₀ x₀ τ₀ 0) y) := by
    rw [rampedModulus_eq_modulusAtTime h hσ]; rfl
  rw [e]
  exact (hM.out P.profile P.profileInv h.standardHypotheses.isAdmissible.isNeckCoordinate).1 _ _ _ (by linarith) (by linarith) hu |>.1

theorem re_chartCentre_add_chartRadius_mul (y : ℂ) : (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * y).re = chartCentreRe P τ₀ x₀ + baseChartRadius P τ₀ x₀ * y.re := by
  simp [chartCentreRe]

theorem neckRescale_re_eq_rescaledDepth_or_sub {σ : ℝ} (hσ : |σ - τ₀| ≤ 1) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    (chartSide P τ₀ x₀ = 1 ∧ neckRescale P.profile P.profileInv (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * y).re =
      rescaledDepth P.profile P.profileInv (chartPointData P τ₀ x₀ τ₀ 0) (σ, y)) ∨
    (chartSide P τ₀ x₀ = -1 ∧ neckRescale P.profile P.profileInv (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * y).re =
      P.rampedModulus σ - rescaledDepth P.profile P.profileInv (chartPointData P τ₀ x₀ τ₀ 0) (σ, y)) := by
  have hw := rampedModulus_bounds_of_abs_sub_le_one h (x₀ := x₀) hσ; have := baseModulus_le_chartModulus h; have := thickRadius_bounds h
  have hu := depthCoord_pos_and_lt_chartModulus h hy
  have e : rescaledDepth P.profile P.profileInv (chartPointData P τ₀ x₀ τ₀ 0) (σ, y) =
      neckRescale P.profile P.profileInv (chartModulus P τ₀) (P.rampedModulus σ) (depthCoord (chartPointData P τ₀ x₀ τ₀ 0) y) := by
    rw [rampedModulus_eq_modulusAtTime h hσ]; rfl
  rw [e, re_chartCentre_add_chartRadius_mul h]
  rcases chartSide_cases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; refine ⟨h1, ?_⟩; rw [h2]; simp [depthCoord, chartPointData, h1, baseChartRadius, chartRadius]
  · right; refine ⟨h1, ?_⟩
    rw [← neckRescale_sub_eq_sub h.standardHypotheses.isAdmissible.isNeckCoordinate (by linarith) (by linarith) hu.1 hu.2, h2]
    congr 1; simp [depthCoord, chartPointData, h1, baseChartRadius, chartRadius]; ring

theorem modulusChange_eq_affine_chartComplexCoordinate {σ : ℝ} (hσ : |σ - τ₀| ≤ 1) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    P.modulusChange (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * y) =
      P.modulusChange (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀) + (baseChartRadius P τ₀ x₀ : ℂ) * chartComplexCoordinate P τ₀ x₀ (σ, y) := by
  have a := (complexCoordinate_chartMap_eq h hσ hy).2.1
  have b := (complexCoordinate_chartMap_eq h hσ (y := 0) (by simp)).2.1
  simp only [mul_zero, add_zero] at b
  rw [a, b]
  have hr : baseChartRadius P τ₀ x₀ ≠ 0 := by
    unfold baseChartRadius; have := (chartDepth_bounds h).1; have := (thickRadius_bounds h).1; exact div_ne_zero (by linarith) (by norm_num)
  have hz : normalizedDepthOffset P.profile P.profileInv (chartPointData P τ₀ x₀ τ₀ 0) (σ, y) * baseChartRadius P τ₀ x₀ =
      neckRescale P.profile P.profileInv (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * y).re -
        neckRescale P.profile P.profileInv (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀).re := by
    have hr' : chartDepth P τ₀ x₀ / 100 ≠ 0 := hr
    have a0 := neckRescale_re_eq_rescaledDepth_or_sub h hσ (y := 0) (by simp)
    simp only [mul_zero, add_zero] at a0
    have hN0 : rescaledCentreDepth P.profile P.profileInv (chartPointData P τ₀ x₀ τ₀ 0) (σ, y) = rescaledDepth P.profile P.profileInv (chartPointData P τ₀ x₀ τ₀ 0) (σ, 0) := by
      simp [rescaledCentreDepth, rescaledDepth, depthCoord, chartPointData]
    have hz0 : normalizedDepthOffset P.profile P.profileInv (chartPointData P τ₀ x₀ τ₀ 0) (σ, y) * baseChartRadius P τ₀ x₀ = chartSide P τ₀ x₀ *
        (rescaledDepth P.profile P.profileInv (chartPointData P τ₀ x₀ τ₀ 0) (σ, y) - rescaledDepth P.profile P.profileInv (chartPointData P τ₀ x₀ τ₀ 0) (σ, 0)) := by
      simp only [normalizedDepthOffset, hN0]
      exact div_mul_cancel₀ _ hr'
    rw [hz0]
    rcases neckRescale_re_eq_rescaledDepth_or_sub h hσ hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases a0 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [h2, h2', h1]; ring
    · rw [h1] at h1'; norm_num at h1'
    · rw [h1] at h1'; norm_num at h1'
    · rw [h2, h2', h1]; ring
  apply Complex.ext
  · simp [chartComplexCoordinate]
    rw [show (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * y).re = (chartCentre P τ₀ x₀).re + baseChartRadius P τ₀ x₀ * y.re by simp] at hz
    linear_combination (-1 : ℝ) * hz
  · simp [chartComplexCoordinate]

end
end MonopoleEquations.NeckCollarCharts
