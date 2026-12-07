import MonopoleEquations.CuspNeckDensities.NeckTwistedCoordinateSmoothness
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

section
variable [hM : Fact NeckRescaleProperties] [Fact NeckRescalingFamilyProperties] [Fact PunctureEstimatesHold] [Fact ProfileFunctionProperties] [hD : Fact SmoothDiffeoFamilyClosure] {P : LengthIndependentData} {τ₀ : ℝ}
  {x₀ : ℂ} (h : ChartHypotheses P τ₀ x₀)
include h

theorem re_chartCentre_add_chartRadius_mul_bounds {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) : 3 * P.thickRadius / 4 ≤ (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * ξ).re ∧
    (chartCentre P τ₀ x₀ + (baseChartRadius P τ₀ x₀ : ℂ) * ξ).re ≤ chartModulus P τ₀ - 3 * P.thickRadius / 4 := by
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

theorem re_chartMap_bounds {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) : 3 * P.thickRadius / 4 ≤ (chartMap P τ₀ x₀ ξ).re ∧
    (chartMap P τ₀ x₀ ξ).re ≤ P.baseModulus - 3 * P.thickRadius / 4 := by
  have := thickRadius_bounds h; have := baseModulus_le_chartModulus h; have hz := re_chartCentre_add_chartRadius_mul_bounds h hξ
  rw [chartMap_eq_neckRescale h hξ]; simp only [add_re, ofReal_re, I_re, mul_zero, sub_zero, add_zero, mul_re,
    ofReal_im, I_im, zero_mul] at hz ⊢
  exact neckRescale_mem_margin h.standardHypotheses.isAdmissible.isNeckCoordinate (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hz.1 hz.2

theorem contDiff_modulusChange {l l' : ℝ} (h1 : 10 < l) (h2 : 10 < l') : ContDiff ℝ ∞ (P.modulusChange l l') := by
  have ho : IsOpen largeModulusPairs := (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  exact ((hD.out (E' := ℝ) largeModulusPairs (fun p : ℝ × ℝ => P.modulusChange p.1 p.2) (fun p => P.modulusChange p.2 p.1)
    (fun p => P.modulusChange p.2 p.1) (fun p => P.modulusChange p.2 p.1)).2.2.2 ho h.standardHypotheses.modulusChangeSpec.isSmoothDiffeomorphFamily (l, l') ⟨h1, h2⟩).1

theorem contDiff_chartMap : ContDiff ℝ ∞ (chartMap P τ₀ x₀) := by
  have := thickRadius_bounds h; have := baseModulus_le_chartModulus h
  exact (contDiff_modulusChange h (by linarith) (by linarith)).comp (contDiff_const.add (contDiff_const.mul contDiff_id))

theorem twistAngleTerm_chartMap (y : ℂ) : twistAngleTerm P (chartMap P τ₀ x₀ y) = -((chartTwistAngle P τ₀ x₀ y : ℝ) : ℂ) * I := by
  simp [twistAngleTerm, chartTwistAngle]

theorem phaseForm_comp_fderiv_chartMap {σ : ℝ} (hσ : |σ - τ₀| ≤ 1) {y : ℂ} (hy : ‖y‖ < 1) :
    (P.phaseForm σ (chartMap P τ₀ x₀ y)).comp (fderiv ℝ (chartMap P τ₀ x₀) y) =
      fderiv ℝ (fun y => (0 : ℂ) + ((chartTwistAngle P τ₀ x₀ y : ℝ) : ℂ) * I) y +
      fderiv ℝ ((fun ζ => -(P.modulusChange (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀) + (baseChartRadius P τ₀ x₀ : ℂ) * ζ)) ∘
        fun y => chartComplexCoordinate P τ₀ x₀ (σ, y)) y := by
  have hb := thickRadius_bounds h; have hl := baseModulus_le_chartModulus h
  have hσ0 : σ ≤ 0 := by linarith [(abs_le.mp hσ).2, h.centreTime_le_neg_three]
  have hl' : P.baseModulus ≤ P.rampedModulus σ := (h.standardHypotheses.coordinateFamilySpec.contDiff_rampedModulus.2 σ).1
  have hψ := re_chartMap_bounds h hy.le
  have hα : P.phaseForm σ (chartMap P τ₀ x₀ y) = P.latticePhaseForm (P.rampedModulus σ) (chartMap P τ₀ x₀ y) := by
    simp [LengthIndependentData.phaseForm, Real.smoothTransition.zero_of_nonpos hσ0]
  rw [hα, latticePhaseForm_on_neck h.standardHypotheses hl' (by linarith [hψ.1]) (by linarith [hψ.2])]
  have hψd : DifferentiableAt ℝ (chartMap P τ₀ x₀) y := ((contDiff_chartMap h).differentiable (by simp)) y
  have hWd : DifferentiableAt ℝ (P.twistedCoordinate (P.rampedModulus σ) 1) (chartMap P τ₀ x₀ y) :=
    ((contDiff_twistedCoordinate h.standardHypotheses hl').differentiable (by simp)) _
  have hBd : DifferentiableAt ℝ (twistAngleTerm P) (chartMap P τ₀ x₀ y) := ((contDiff_twistAngleTerm h.standardHypotheses).differentiable (by simp)) _
  have c1 := fderiv_comp y hWd hψd
  have c2 := fderiv_comp y hBd hψd
  have e1 : P.twistedCoordinate (P.rampedModulus σ) 1 ∘ chartMap P τ₀ x₀ =ᶠ[𝓝 y] fun y =>
      P.modulusChange (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀) + (baseChartRadius P τ₀ x₀ : ℂ) * chartComplexCoordinate P τ₀ x₀ (σ, y) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hy)] with y' hy'
    have hy'' : ‖y'‖ ≤ 1 := (mem_ball_zero_iff.mp hy').le
    simp only [Function.comp]
    rw [← (h.standardHypotheses.coordinateFamilySpec.complexCoordinate_eq_of_small_time σ P.baseBound (by linarith) _).1 (by linarith), (complexCoordinate_chartMap_eq h hσ hy'').1, modulusChange_eq_affine_chartComplexCoordinate h hσ hy'']
  have e2 : twistAngleTerm P ∘ chartMap P τ₀ x₀ = fun y => -(((chartTwistAngle P τ₀ x₀ y : ℝ) : ℂ) * I) := by
    funext y'; simp only [Function.comp, twistAngleTerm_chartMap h]; ring
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.neg_comp, ← c1, ← c2, e1.fderiv_eq, e2, fderiv_fun_neg]
  have e3 : ((fun ζ => -(P.modulusChange (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀) + (baseChartRadius P τ₀ x₀ : ℂ) * ζ)) ∘
      fun y => chartComplexCoordinate P τ₀ x₀ (σ, y)) = fun y =>
        -(P.modulusChange (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀) + (baseChartRadius P τ₀ x₀ : ℂ) * chartComplexCoordinate P τ₀ x₀ (σ, y)) := rfl
  rw [e3, fderiv_fun_neg]
  simp only [zero_add]
  abel

end
end MonopoleEquations.NeckCollarCharts
