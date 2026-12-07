import MonopoleEquations.CuspNeckDensities.CollarChartAffineCoordinate
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

section
variable [hM : Fact NeckRescaleProperties] [Fact NeckRescalingFamilyProperties] [Fact PunctureEstimatesHold] [Fact ProfileFunctionProperties] {P : LengthIndependentData} {τ₀ : ℝ} {x₀ : ℂ}
  (h : ChartHypotheses P τ₀ x₀)
include h

theorem baseChartRadius_pos : 0 < baseChartRadius P τ₀ x₀ := by unfold baseChartRadius; have := (chartDepth_bounds h).1; have := (thickRadius_bounds h).1; linarith

theorem chartDensity_eq (σ : ℝ) (hσ : |σ - τ₀| ≤ 1) (y : ℂ) : chartDensity P τ₀ x₀ (σ, y) =
    -2 * Real.log ((P.constants.lengthOffset + 2 * rescaledDepth P.profile P.profileInv (chartPointData P τ₀ x₀ τ₀ 0) (σ, y)) / baseChartRadius P τ₀ x₀) + 2 * Real.log P.constants.lengthOffset +
      regularizedLogSincProfile ((2 * P.rampedModulus σ + 2 * P.constants.lengthOffset)⁻¹ * (P.constants.lengthOffset + 2 * rescaledDepth P.profile P.profileInv (chartPointData P τ₀ x₀ τ₀ 0) (σ, y))) -
      regularizedLogSincProfile ((2 * P.rampedModulus σ + 2 * P.constants.lengthOffset)⁻¹ * P.constants.lengthOffset) +
      logSincProfile (1 - (2 * P.rampedModulus σ + 2 * P.constants.lengthOffset)⁻¹ * (P.constants.lengthOffset + 2 * rescaledDepth P.profile P.profileInv (chartPointData P τ₀ x₀ τ₀ 0) (σ, y))) -
      logSincProfile (1 - (2 * P.rampedModulus σ + 2 * P.constants.lengthOffset)⁻¹ * P.constants.lengthOffset) := by
  simp only [chartDensity, rescaledChartDensity, scaledPosition, inverseScale, rampedModulus_eq_modulusAtTime h hσ]; rfl

theorem density_chartMap_add_logNorm_chartRadius (t σ : ℝ) (hσ : |σ - τ₀| ≤ 1) {y : ℂ} (hy : ‖y‖ ≤ 1) :
    P.density t σ P.baseBound (chartMap P τ₀ x₀ y) + 2 * logNorm (baseChartRadius P τ₀ x₀ : ℂ) = chartDensity P τ₀ x₀ (σ, y) := by
  have hZ := complexCoordinate_chartMap_eq h hσ hy
  have hb := thickRadius_bounds h; have hl := baseModulus_le_chartModulus h; have hw := rampedModulus_bounds_of_abs_sub_le_one h (x₀ := x₀) hσ
  have hc := constants_bounds h
  have hσ1 : σ - 1 ≤ 0 := by linarith [(abs_le.mp hσ).2, h.centreTime_le_neg_three]
  have := (h.standardHypotheses.coordinateFamilySpec.contDiff_rampedModulus.2 σ).1
  have hW : P.twistedCoordinate (P.rampedModulus σ) 1 (chartMap P τ₀ x₀ y) =
      P.modulusChange (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * y) := by
    rw [← (h.standardHypotheses.coordinateFamilySpec.complexCoordinate_eq_of_small_time σ P.baseBound (by linarith) _).1 (by linarith)]; exact hZ.1
  simp only [LengthIndependentData.density, Real.smoothTransition.zero_of_nonpos hσ1, sub_zero, one_mul, zero_mul, add_zero]
  rw [hW, h.standardHypotheses.initialDensityProperties.initialDensity_eq_neckProfile_of_re _ t (by linarith) _ (by linarith [hZ.2.2.1]) (by linarith [hZ.2.2.2])]
  have hre : (P.modulusChange (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * y)).re =
      neckRescale P.profile P.profileInv (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * y).re := by rw [hZ.2.1]; simp
  have hρ := baseChartRadius_pos h
  have hlg : logNorm (baseChartRadius P τ₀ x₀ : ℂ) = Real.log (baseChartRadius P τ₀ x₀) := by
    simp [logNorm, Complex.norm_real, abs_of_pos hρ]
  have hN := rescaledDepth_pos_and_lt_rampedModulus h hσ hy
  rw [hre, hlg, chartDensity_eq h σ hσ y]
  rcases neckRescale_re_eq_rescaledDepth_or_sub h hσ hy with ⟨_, h2⟩ | ⟨_, h2⟩
  · rw [h2]; exact selfInteractionTerm_add_farInteractionTerm_eq _ _ (P.rampedModulus σ) _ _ hc.2.1 rfl hN.1 hρ
  · rw [h2]; exact selfInteractionTerm_add_farInteractionTerm_sub_eq _ _ (P.rampedModulus σ) _ _ hc.2.1 rfl hN.1 hN.2 hρ

end
end MonopoleEquations.NeckCollarCharts
