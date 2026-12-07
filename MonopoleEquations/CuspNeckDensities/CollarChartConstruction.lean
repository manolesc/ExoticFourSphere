import MonopoleEquations.CuspNeckDensities.NeckRescaleCollarCharts
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

section
variable (P : LengthIndependentData) (τ₀ : ℝ) (x₀ : ℂ)
def chartModulus : ℝ := P.rampedModulus τ₀
def chartCentre : ℂ := P.modulusChange P.baseModulus (chartModulus P τ₀) x₀
def chartCentreRe : ℝ := (chartCentre P τ₀ x₀).re
def chartDepth : ℝ := min (chartCentreRe P τ₀ x₀) (chartModulus P τ₀ - chartCentreRe P τ₀ x₀)
def chartSide : ℝ := if chartCentreRe P τ₀ x₀ ≤ chartModulus P τ₀ / 2 then 1 else -1
def chartPointData (σ : ℝ) (ξ : ℂ) : ChartPointData := ⟨chartModulus P τ₀, τ₀, chartDepth P τ₀ x₀, chartSide P τ₀ x₀, σ, ξ⟩
def baseChartRadius : ℝ := chartDepth P τ₀ x₀ / 100
def chartMap (ξ : ℂ) : ℂ := P.modulusChange (chartModulus P τ₀) P.baseModulus (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * ξ)
def chartComplexCoordinate (x : ℝ × ℂ) : ℂ := (normalizedDepthOffset P.profile P.profileInv (chartPointData P τ₀ x₀ τ₀ 0) x : ℂ) + (x.2.im : ℂ) * I
def chartDensity (x : ℝ × ℂ) : ℝ := rescaledChartDensity P.profile P.profileInv P.constants.lengthOffset (chartPointData P τ₀ x₀ τ₀ 0) x
def chartTwistAngle (ξ : ℂ) : ℝ := -π * P.twists.areaTwist ((chartMap P τ₀ x₀ ξ).re / P.baseModulus)
end

structure ChartHypotheses (P : LengthIndependentData) (τ₀ : ℝ) (x₀ : ℂ) : Prop where
  standardHypotheses : P.StandardHypotheses
  centreTime_le_neg_three : τ₀ ≤ -3
  thickRadius_le_re_centre : P.thickRadius ≤ x₀.re
  re_le_baseModulus_sub_thickRadius : x₀.re ≤ P.baseModulus - P.thickRadius

section
variable [Fact NeckRescalingFamilyProperties] [Fact NeckRescaleProperties] {P : LengthIndependentData} {τ₀ : ℝ} {x₀ : ℂ} (h : ChartHypotheses P τ₀ x₀)
include h

theorem constants_bounds : 20 ≤ P.constants.initialDepth ∧ 1 ≤ P.constants.lengthOffset ∧ P.constants.initialDepth + 2 ≤ P.constants.terminalDepth ∧ 100 * (P.constants.terminalDepth + P.constants.lengthOffset) ≤ P.baseModulus ∧
    P.thickRadius = P.constants.terminalDepth + 10 := ⟨h.standardHypotheses.isAdmissible.twenty_le_initialDepth, h.standardHypotheses.isAdmissible.one_le_lengthOffset, h.standardHypotheses.isAdmissible.initialDepth_add_two_le_terminalDepth, h.standardHypotheses.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le, rfl⟩

theorem thickRadius_bounds : 32 ≤ P.thickRadius ∧ 50 * P.thickRadius ≤ P.baseModulus ∧ 2300 ≤ P.baseModulus ∧ 100 * P.constants.lengthOffset ≤ P.baseModulus := by
  obtain ⟨a, b, c, d, e⟩ := constants_bounds h
  rw [e]; refine ⟨by linarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem rampedModulus_eq_of_le {σ : ℝ} (hσ : σ ≤ -2) : P.rampedModulus σ = P.baseModulus * Real.exp (-σ - 1) := (h.standardHypotheses.coordinateFamilySpec.contDiff_rampedModulus.2 σ).2.2.1 hσ

theorem chartModulus_eq : chartModulus P τ₀ = P.baseModulus * Real.exp (-τ₀ - 1) := rampedModulus_eq_of_le h (by linarith [h.centreTime_le_neg_three])

theorem baseModulus_le_chartModulus : P.baseModulus ≤ chartModulus P τ₀ := by
  rw [chartModulus_eq h]
  have : 1 ≤ Real.exp (-τ₀ - 1) := Real.one_le_exp (by linarith [h.centreTime_le_neg_three])
  have := (thickRadius_bounds h).2.2.1
  nlinarith

theorem rampedModulus_eq_modulusAtTime {σ : ℝ} (hσ : |σ - τ₀| ≤ 1) : P.rampedModulus σ = modulusAtTime (chartPointData P τ₀ x₀ τ₀ 0) σ := by
  have h1 := abs_le.mp hσ
  rw [rampedModulus_eq_of_le h (by linarith [h.centreTime_le_neg_three]), modulusAtTime]
  simp only [chartPointData, chartModulus_eq h, mul_assoc, ← Real.exp_add]; ring_nf

theorem chartCentreRe_eq_neckRescale : chartCentreRe P τ₀ x₀ = neckRescale P.profile P.profileInv P.baseModulus (chartModulus P τ₀) x₀.re := by
  have := thickRadius_bounds h; have := baseModulus_le_chartModulus h
  rw [chartCentreRe, chartCentre, modulusChange_eq_neckRescale P h.standardHypotheses (by linarith) (by linarith) x₀ (by linarith [h.thickRadius_le_re_centre]) (by linarith [h.re_le_baseModulus_sub_thickRadius])]
  simp

theorem chartCentreRe_mem_margin : P.thickRadius ≤ chartCentreRe P τ₀ x₀ ∧ chartCentreRe P τ₀ x₀ ≤ chartModulus P τ₀ - P.thickRadius := by
  have := thickRadius_bounds h; have := baseModulus_le_chartModulus h
  rw [chartCentreRe_eq_neckRescale h]
  exact neckRescale_mem_margin h.standardHypotheses.isAdmissible.isNeckCoordinate (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) h.thickRadius_le_re_centre h.re_le_baseModulus_sub_thickRadius

theorem chartDepth_bounds : P.thickRadius ≤ chartDepth P τ₀ x₀ ∧ chartDepth P τ₀ x₀ ≤ chartModulus P τ₀ / 2 ∧ chartDepth P τ₀ x₀ ≤ chartCentreRe P τ₀ x₀ ∧
    chartDepth P τ₀ x₀ ≤ chartModulus P τ₀ - chartCentreRe P τ₀ x₀ := by
  have := chartCentreRe_mem_margin h
  unfold chartDepth
  refine ⟨le_min this.1 (by linarith), ?_, min_le_left _ _, min_le_right _ _⟩
  rcases le_total (chartCentreRe P τ₀ x₀) (chartModulus P τ₀ - chartCentreRe P τ₀ x₀) with h' | h'
  · rw [min_eq_left h']; linarith
  · rw [min_eq_right h']; linarith

theorem chartSide_cases : (chartSide P τ₀ x₀ = 1 ∧ chartCentreRe P τ₀ x₀ = chartDepth P τ₀ x₀) ∨
    (chartSide P τ₀ x₀ = -1 ∧ chartCentreRe P τ₀ x₀ = chartModulus P τ₀ - chartDepth P τ₀ x₀) := by
  unfold chartSide chartDepth
  split_ifs with h'
  · left; exact ⟨rfl, (min_eq_left (by linarith)).symm⟩
  · right; refine ⟨rfl, ?_⟩; rw [min_eq_right (by linarith)]; ring

theorem chartPointData_isAdmissible {σ : ℝ} {ξ : ℂ} (hσ : |σ - τ₀| ≤ 1) (hξ : ‖ξ‖ ≤ 1) : (chartPointData P τ₀ x₀ σ ξ).IsAdmissible P.constants.lengthOffset := by
  have := thickRadius_bounds h; have := baseModulus_le_chartModulus h; have := chartDepth_bounds h
  refine ⟨h.standardHypotheses.isAdmissible.one_le_lengthOffset, by simp [chartPointData]; linarith, by simp [chartPointData]; linarith, by simp [chartPointData]; linarith,
    by simp [chartPointData]; linarith, ?_, hσ, hξ⟩
  simp only [chartPointData]; unfold chartSide; split_ifs <;> simp

theorem re_chartCentre_add_mem_margin {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) : P.thickRadius / 2 ≤ (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * ξ).re ∧
    (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * ξ).re ≤ chartModulus P τ₀ - P.thickRadius / 2 := by
  have h1 := chartCentreRe_mem_margin h; have h2 := chartDepth_bounds h
  have hr : |baseChartRadius P τ₀ x₀ * ξ.re| ≤ baseChartRadius P τ₀ x₀ := by
    rw [abs_mul, abs_of_pos (by unfold baseChartRadius; linarith [(thickRadius_bounds h).1])]
    exact mul_le_of_le_one_right (by unfold baseChartRadius; linarith [(thickRadius_bounds h).1]) ((abs_re_le_norm ξ).trans hξ)
  have hr' := abs_le.mp hr
  simp only [add_re, re_ofReal_mul]
  rw [show (chartCentre P τ₀ x₀).re = chartCentreRe P τ₀ x₀ from rfl]
  unfold baseChartRadius at hr' ⊢
  have := (thickRadius_bounds h).1
  constructor <;> linarith [hr'.1, hr'.2]

theorem chartMap_eq_neckRescale {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) : chartMap P τ₀ x₀ ξ =
    neckRescale P.profile P.profileInv (chartModulus P τ₀) P.baseModulus (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * ξ).re +
      (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * ξ).im * I := by
  have := thickRadius_bounds h; have := baseModulus_le_chartModulus h; have := re_chartCentre_add_mem_margin h hξ
  exact modulusChange_eq_neckRescale P h.standardHypotheses (by linarith) (by linarith) _ (by linarith) (by linarith)

theorem re_chartMap_mem_margin {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) : P.thickRadius / 2 ≤ (chartMap P τ₀ x₀ ξ).re ∧ (chartMap P τ₀ x₀ ξ).re ≤ P.baseModulus - P.thickRadius / 2 := by
  have := thickRadius_bounds h; have := baseModulus_le_chartModulus h; have hz := re_chartCentre_add_mem_margin h hξ
  rw [chartMap_eq_neckRescale h hξ]; simp only [add_re, ofReal_re, I_re, mul_zero, sub_zero, add_zero, mul_re,
    ofReal_im, I_im, zero_mul] at hz ⊢
  exact neckRescale_mem_margin h.standardHypotheses.isAdmissible.isNeckCoordinate (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hz.1 hz.2

theorem chartMap_zero : chartMap P τ₀ x₀ 0 = x₀ := by
  have := thickRadius_bounds h; have := baseModulus_le_chartModulus h
  simp only [chartMap, mul_zero, add_zero, chartCentre]
  have g := h.standardHypotheses.modulusChangeSpec.modulusChange_comp P.baseModulus (chartModulus P τ₀) P.baseModulus (by linarith) (by linarith) (by linarith) x₀
  rw [g.1, (h.standardHypotheses.modulusChangeSpec.modulusChange_comp P.baseModulus P.baseModulus P.baseModulus (by linarith) (by linarith) (by linarith) x₀).2]

end
end MonopoleEquations.NeckCollarCharts
