import MonopoleEquations.CuspNeckDensities.NeckChartMapSmoothness
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NeckCollarCharts
open MonopoleEquations MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem exists_bound_iteratedFDeriv_of_hasUniformDerivBounds {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {A : ℝ} {g : AdmissibleChartPoint A → ℝ × ℂ → F}
    (hg : HasUniformDerivBounds 15 pointSet 1 g) : ∃ C, 0 ≤ C ∧ ∀ i, IsSmoothNear (g i) (i.1.pointTime, i.1.pointCoord) ∧
      ∀ j ≤ 15, ‖iteratedFDeriv ℝ j (g i) (i.1.pointTime, i.1.pointCoord)‖ ≤ C := by
  obtain ⟨C, hC, hb⟩ := hg.2
  refine ⟨C, hC, fun i => ⟨hg.1 i _ rfl, fun j hj => by simpa using hb i _ rfl j hj⟩⟩

theorem hasUniformDerivBounds_normalizedDepthOffset_add_im [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] [Fact NeckRescaleProperties] {G Gi : ℝ → ℝ} (hG : IsNeckCoordinate G Gi)
    {A : ℝ} : HasUniformDerivBounds 15 pointSet 1 (fun (i : AdmissibleChartPoint A) (x : ℝ × ℂ) => (normalizedDepthOffset G Gi i.1 x : ℂ) + (x.2.im : ℂ) * I) := by
  have a := hasUniformDerivBounds_clm_comp Complex.ofRealCLM (hasUniformDerivBounds_normalizedDepthOffset hG (A := A))
  have b := hasUniformDerivBounds_affine 15 pointSet 1 (fun (_ : AdmissibleChartPoint A) => (0 : ℂ))
    (fun _ => ContinuousLinearMap.smulRight (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) I)
    ⟨1, fun i => ⟨by
      simp only [Pi.one_apply, mul_one]
      rw [ContinuousLinearMap.norm_smulRight_apply, Complex.norm_I, mul_one]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
        rw [Complex.imCLM_norm, one_mul]; exact ContinuousLinearMap.norm_snd_le ℝ ℝ ℂ), fun x hx => by
      rw [eq_of_mem_pointSet hx]
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', Complex.imCLM_apply, zero_add, Pi.one_apply, mul_one]
      rw [norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs]
      exact (abs_im_le_norm _).trans i.2.2.2.2.2.2.2.2⟩⟩ (fun _ => zero_le_one)
  refine hasUniformDerivBounds_congr _ (hasUniformDerivBounds_add a b) fun i x _ => eventuallyEq_nhds_of_forall_eq (fun y => ?_) x
  simp [Complex.ofRealCLM_apply]

section
variable [hM : Fact NeckRescaleProperties] [Fact NeckRescalingFamilyProperties] [Fact PunctureEstimatesHold] [Fact ProfileFunctionProperties] [hD : Fact SmoothDiffeoFamilyClosure] {P : LengthIndependentData} {τ₀ : ℝ}
  {x₀ : ℂ} (h : ChartHypotheses P τ₀ x₀)
include h

theorem chartComplexCoordinate_center_eq_of_norm_le_one {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) : chartComplexCoordinate P τ₀ x₀ (τ₀, ξ) = ξ := by
  have hb := thickRadius_bounds h; have hl := baseModulus_le_chartModulus h; have hd := chartDepth_bounds h
  have hu := depthCoord_pos_and_lt_chartModulus h hξ
  have hL : modulusAtTime (chartPointData P τ₀ x₀ τ₀ 0) τ₀ = chartModulus P τ₀ := by simp [modulusAtTime, chartPointData]
  have e1 : rescaledDepth P.profile P.profileInv (chartPointData P τ₀ x₀ τ₀ 0) (τ₀, ξ) = depthCoord (chartPointData P τ₀ x₀ τ₀ 0) ξ := by
    show neckRescale P.profile P.profileInv (chartModulus P τ₀) (modulusAtTime (chartPointData P τ₀ x₀ τ₀ 0) τ₀) (depthCoord (chartPointData P τ₀ x₀ τ₀ 0) ξ) = _
    rw [hL]; exact neckRescale_self_self h.standardHypotheses.isAdmissible.isNeckCoordinate (by linarith) hu.1 hu.2
  have e2 : rescaledCentreDepth P.profile P.profileInv (chartPointData P τ₀ x₀ τ₀ 0) (τ₀, ξ) = chartDepth P τ₀ x₀ := by
    show neckRescale P.profile P.profileInv (chartModulus P τ₀) (modulusAtTime (chartPointData P τ₀ x₀ τ₀ 0) τ₀) (chartDepth P τ₀ x₀) = _
    rw [hL]; exact neckRescale_self_self h.standardHypotheses.isAdmissible.isNeckCoordinate (by linarith) (by linarith) (by linarith)
  have hr : chartDepth P τ₀ x₀ / 100 ≠ 0 := div_ne_zero (by linarith) (by norm_num)
  have hz : normalizedDepthOffset P.profile P.profileInv (chartPointData P τ₀ x₀ τ₀ 0) (τ₀, ξ) = ξ.re := by
    have hε : chartSide P τ₀ x₀ * chartSide P τ₀ x₀ = 1 := by rcases chartSide_cases h with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> norm_num
    have e3 : normalizedDepthOffset P.profile P.profileInv (chartPointData P τ₀ x₀ τ₀ 0) (τ₀, ξ) =
        chartSide P τ₀ x₀ * (depthCoord (chartPointData P τ₀ x₀ τ₀ 0) ξ - chartDepth P τ₀ x₀) / (chartDepth P τ₀ x₀ / 100) := by
      unfold normalizedDepthOffset; rw [e1, e2]; rfl
    have e4 : depthCoord (chartPointData P τ₀ x₀ τ₀ 0) ξ - chartDepth P τ₀ x₀ = chartSide P τ₀ x₀ * (chartDepth P τ₀ x₀ / 100) * ξ.re := by
      simp [depthCoord, chartPointData, chartRadius]
    rw [e3, e4]
    calc chartSide P τ₀ x₀ * (chartSide P τ₀ x₀ * (chartDepth P τ₀ x₀ / 100) * ξ.re) / (chartDepth P τ₀ x₀ / 100)
        = (chartSide P τ₀ x₀ * chartSide P τ₀ x₀) * ξ.re * ((chartDepth P τ₀ x₀ / 100) / (chartDepth P τ₀ x₀ / 100)) := by ring
      _ = ξ.re := by rw [hε, div_self hr]; ring
  apply Complex.ext <;> simp [chartComplexCoordinate, hz]

theorem carriesHolomorphicallyAt_fibreData_chartMap (t : ℝ) {σ : ℝ} (hσ : |σ - τ₀| ≤ 1) {ξ : ℂ} (hξ : ‖ξ‖ < 1) :
    CarriesHolomorphicallyAt ⟨fun y => chartComplexCoordinate P τ₀ x₀ (σ, y), fun y => chartDensity P τ₀ x₀ (σ, y),
      fderiv ℝ fun y => (fun _ : ℝ × ℂ => (0 : ℂ)) (σ, y) + (chartTwistAngle P τ₀ x₀ y : ℂ) * I⟩
      (P.fibreData t σ P.baseBound) (chartMap P τ₀ x₀) ξ := by
  have hρ := baseChartRadius_pos h
  refine ⟨fun ζ => P.modulusChange (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀) + (baseChartRadius P τ₀ x₀ : ℂ) * ζ,
    fun ζ => -(P.modulusChange (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀) + (baseChartRadius P τ₀ x₀ : ℂ) * ζ),
    analyticAt_const.add (analyticAt_const.mul analyticAt_id), ?_,
    (analyticAt_const.add (analyticAt_const.mul analyticAt_id)).neg,
    Filter.Eventually.of_forall fun y => (contDiff_chartMap h).contDiffAt, ?_⟩
  · have : deriv (fun ζ => P.modulusChange (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀) + (baseChartRadius P τ₀ x₀ : ℂ) * ζ) (chartComplexCoordinate P τ₀ x₀ (σ, ξ)) =
        (baseChartRadius P τ₀ x₀ : ℂ) := by
      simpa using (((hasDerivAt_id _).const_mul (baseChartRadius P τ₀ x₀ : ℂ)).const_add _).deriv
    rw [this]; exact_mod_cast hρ.ne'
  · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hξ)] with y hy
    have hy1 : ‖y‖ < 1 := mem_ball_zero_iff.mp hy
    have hd : deriv (fun ζ => P.modulusChange (chartModulus P τ₀) (P.rampedModulus σ) (chartCentre P τ₀ x₀) + (baseChartRadius P τ₀ x₀ : ℂ) * ζ) (chartComplexCoordinate P τ₀ x₀ (σ, y)) =
        (baseChartRadius P τ₀ x₀ : ℂ) := by
      simpa using (((hasDerivAt_id _).const_mul (baseChartRadius P τ₀ x₀ : ℂ)).const_add _).deriv
    refine ⟨?_, ?_, ?_⟩
    · show P.complexCoordinate σ P.baseBound (chartMap P τ₀ x₀ y) = _
      rw [(complexCoordinate_chartMap_eq h hσ hy1.le).1, modulusChange_eq_affine_chartComplexCoordinate h hσ hy1.le]
    · show P.density t σ P.baseBound (chartMap P τ₀ x₀ y) + _ = _
      rw [hd]; exact density_chartMap_add_logNorm_chartRadius h t σ hσ hy1.le
    · exact phaseForm_comp_fderiv_chartMap h hσ hy1

end
end MonopoleEquations.NeckCollarCharts
