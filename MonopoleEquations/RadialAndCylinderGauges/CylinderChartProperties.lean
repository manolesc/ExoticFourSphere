import MonopoleEquations.RadialAndCylinderGauges.CoshInterpolatedWarps
open scoped ContDiff Topology Nat
open Set Metric
noncomputable section
namespace MonopoleEquations
namespace ExpCompositionDerivBounds
open PlanarFieldEquations

theorem conformalCoordChange_exp_cylinderMetric (hM : InterpolatedMetricFamilyProperties) (τ : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ConformalCoordChange Set.univ (cylinderMetric τ) puncturedPlane (warpedMetric τ) Complex.exp (fun w => w.im) ∧
      ∀ w : ℂ, w.re ≤ -1 → (cylinderMetric τ).logConformalFactor w = coneExponent τ * w.re := by
  obtain ⟨hsm, hP, hQ, -⟩ := hM.2.2.2.2.2.1 τ hτ
  have hmaps : MapsTo Complex.exp univ puncturedPlane := fun x _ => mem_puncturedPlane.2 (Complex.exp_ne_zero x)
  refine ⟨⟨?_, hsm, Complex.differentiable_exp.differentiableOn, hmaps,
    Complex.imCLM.contDiff.contDiffOn, ?_, fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  · refine { isOpen := isOpen_univ, contDiffOn_logConformalFactor := ?_, contDiffOn_firstFiberWarp := ?_, contDiffOn_secondFiberWarp := ?_, fiberWarps_pos := ?_ }
    · exact (hsm.contDiffOn_logConformalFactor.comp contDiff_complexExp.contDiffOn hmaps).add Complex.reCLM.contDiff.contDiffOn
    · exact (hP.comp contDiff_complexExp).contDiffOn
    · exact (hQ.comp contDiff_complexExp).contDiffOn
    · intro z _
      exact ⟨lt_of_lt_of_le one_pos (one_le_coshReInterp τ hτ (Complex.exp z)),
        lt_of_lt_of_le one_pos (one_le_coshImInterp τ hτ (Complex.exp z))⟩
  · intro w _
    rw [Complex.deriv_exp]
    show Complex.exp w = ↑(Real.exp ((warpedMetric τ).logConformalFactor (Complex.exp w) + w.re - (warpedMetric τ).logConformalFactor (Complex.exp w))) *
      Complex.exp (↑w.im * Complex.I)
    rw [add_sub_cancel_left, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]
  · intro w hw
    have he1 : Real.exp (-1) ≤ 1 / 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    have hn : ‖Complex.exp w‖ ≤ 1 / 2 := by
      rw [Complex.norm_exp]; exact (Real.exp_le_exp.2 hw).trans he1
    have hc : radialCutoff (Complex.exp w) = 1 := (hM.2.1 (Complex.exp w)).2.2.1 hn
    show (coneExponent τ - 1) * radialCutoff (Complex.exp w) * Real.log ‖Complex.exp w‖ + w.re = coneExponent τ * w.re
    rw [hc, Complex.norm_exp, Real.log_exp]; ring

theorem iteratedFDerivNorm_deriv_logWarp_le_exp (hM : InterpolatedMetricFamilyProperties) : ∀ j, ∃ C, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ w : ℂ, w.re ≤ 0 →
    iteratedFDerivNorm j (derivAlongReal (logFirstFiberWarp (cylinderMetric τ))) w + iteratedFDerivNorm j (derivAlongImag (logFirstFiberWarp (cylinderMetric τ))) w + iteratedFDerivNorm j (derivAlongReal (logSecondFiberWarp (cylinderMetric τ))) w +
      iteratedFDerivNorm j (derivAlongImag (logSecondFiberWarp (cylinderMetric τ))) w ≤ C * Real.exp (2 * w.re) := by
  have hchi : ContDiff ℝ ∞ radialCutoff := hM.1
  obtain ⟨K, hK⟩ := scaledDerivBound_iff_expBounded_comp_exp 2
  obtain ⟨CP, hCPm, hCP⟩ := exists_monotone_scaledDerivBound_of_even logCoshReInterp (contDiff_logCoshReInterp hchi) logCoshReInterp_zero logCoshReInterp_neg
  obtain ⟨CQ, hCQm, hCQ⟩ := exists_monotone_scaledDerivBound_of_even logCoshImInterp (contDiff_logCoshImInterp hchi) logCoshImInterp_zero logCoshImInterp_neg
  intro j
  refine ⟨2 * (K (j + 1) * CP (j + 1)) + 2 * (K (j + 1) * CQ (j + 1)), fun τ hτ w hw => ?_⟩
  have hPs : ContDiff ℝ ∞ (fun z => logCoshReInterp (τ, z)) := (contDiff_logCoshReInterp hchi).comp (contDiff_const.prodMk contDiff_id)
  have hQs : ContDiff ℝ ∞ (fun z => logCoshImInterp (τ, z)) := (contDiff_logCoshImInterp hchi).comp (contDiff_const.prodMk contDiff_id)
  have cP : ‖iteratedFDeriv ℝ (j + 1) (fun w => logCoshReInterp (τ, Complex.exp w)) w‖ ≤
      K (j + 1) * CP (j + 1) * Real.exp (2 * w.re) :=
    (hK ℝ (fun z => logCoshReInterp (τ, z)) CP hPs.contDiffOn hCPm).1 (hCP τ hτ) (j + 1) w hw
  have cQ : ‖iteratedFDeriv ℝ (j + 1) (fun w => logCoshImInterp (τ, Complex.exp w)) w‖ ≤
      K (j + 1) * CQ (j + 1) * Real.exp (2 * w.re) :=
    (hK ℝ (fun z => logCoshImInterp (τ, z)) CQ hQs.contDiffOn hCQm).1 (hCQ τ hτ) (j + 1) w hw
  have eP : logFirstFiberWarp (cylinderMetric τ) = fun w => logCoshReInterp (τ, Complex.exp w) := by
    funext w; exact congrFun (logFirstFiberWarp_warpedMetric_eq τ hτ) (Complex.exp w)
  have eQ : logSecondFiberWarp (cylinderMetric τ) = fun w => logCoshImInterp (τ, Complex.exp w) := by
    funext w; exact congrFun (logSecondFiberWarp_warpedMetric_eq τ hτ) (Complex.exp w)
  have gP : ContDiff ℝ ∞ (fun w => logCoshReInterp (τ, Complex.exp w)) := hPs.comp contDiff_complexExp
  have gQ : ContDiff ℝ ∞ (fun w => logCoshImInterp (τ, Complex.exp w)) := hQs.comp contDiff_complexExp
  rw [eP, eQ]
  have h1 : iteratedFDerivNorm j (derivAlongReal (fun w => logCoshReInterp (τ, Complex.exp w))) w ≤ _ := norm_iteratedFDeriv_fderiv_apply_le _ gP 1 (by simp) j w
  have h2 : iteratedFDerivNorm j (derivAlongImag (fun w => logCoshReInterp (τ, Complex.exp w))) w ≤ _ := norm_iteratedFDeriv_fderiv_apply_le _ gP Complex.I (by simp) j w
  have h3 : iteratedFDerivNorm j (derivAlongReal (fun w => logCoshImInterp (τ, Complex.exp w))) w ≤ _ := norm_iteratedFDeriv_fderiv_apply_le _ gQ 1 (by simp) j w
  have h4 : iteratedFDerivNorm j (derivAlongImag (fun w => logCoshImInterp (τ, Complex.exp w))) w ≤ _ := norm_iteratedFDeriv_fderiv_apply_le _ gQ Complex.I (by simp) j w
  calc _ ≤ 2 * (K (j + 1) * CP (j + 1) * Real.exp (2 * w.re)) +
        2 * (K (j + 1) * CQ (j + 1) * Real.exp (2 * w.re)) := by linarith
    _ = _ := by ring

end ExpCompositionDerivBounds
open ExpCompositionDerivBounds

theorem cylinderChartProperties_holds [Fact InterpolatedMetricFamilyProperties] : CylinderChartProperties :=
  ⟨fun τ hτ => conformalCoordChange_exp_cylinderMetric Fact.out τ hτ, iteratedFDerivNorm_deriv_logWarp_le_exp Fact.out, scaledDerivBound_iff_expBounded_comp_exp⟩

instance instFactCylinderChartProperties [Fact InterpolatedMetricFamilyProperties] : Fact CylinderChartProperties := ⟨cylinderChartProperties_holds⟩

end MonopoleEquations
