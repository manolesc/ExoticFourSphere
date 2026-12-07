import MonopoleEquations.ChartVolumeGradientBounds.BubbleGluingConditions
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace InitialTimeFunctionGradient

theorem continuous_secondComplexCoord : Continuous (fun x : RealFourSpace => secondComplexCoordinate x) := by
  have e : (fun x : RealFourSpace => secondComplexCoordinate x) = fun x => (x 2 : ℂ) + (x 3 : ℂ) * Complex.I := by
    funext x; apply Complex.ext <;> simp [secondComplexCoordinate, realFourSpaceToComplexPair]
  rw [e]
  have h2 : Continuous (fun x : RealFourSpace => x 2) := by fun_prop
  have h3 : Continuous (fun x : RealFourSpace => x 3) := by fun_prop
  exact (Complex.continuous_ofReal.comp h2).add ((Complex.continuous_ofReal.comp h3).mul continuous_const)

theorem hasDerivAt_ramp (hR : CutoffFunctionProperties) (t : ℝ) : HasDerivAt ramp (smoothStep t) t := by
  have h := ((hR.contDiff_ramp.differentiable (by simp)) t).hasDerivAt
  rwa [(hR.ramp_values t).2.2.1] at h

theorem abs_smoothStep_le_one (t : ℝ) : |smoothStep t| ≤ 1 := by
  rw [abs_of_nonneg (Real.smoothTransition.nonneg t)]; exact Real.smoothTransition.le_one t

theorem norm_fderiv_softCap_ramp_le (hR : CutoffFunctionProperties) (R C c1 c2 c3 : ℝ) (hC : 1 ≤ C) (f0 f1 : RealFourSpace → ℝ) (ξ : RealFourSpace)
    (h0 : DifferentiableAt ℝ f0 ξ) (h1 : DifferentiableAt ℝ f1 ξ)
    (b0 : ‖fderiv ℝ f0 ξ‖ ≤ 1 / 10 ^ 6) (b1 : ‖fderiv ℝ f1 ξ‖ ≤ 1 / 10 ^ 6) :
    ‖fderiv ℝ (fun η => R + 2 - softCap R ((ramp (f0 η - c1) + ramp (c2 - f0 η) + ramp (f1 η - c3)) / C)) ξ‖
      ≤ (4 * C)⁻¹ := by
  have e0 := h0.hasFDerivAt
  have e1 := h1.hasFDerivAt
  set f0' := fderiv ℝ f0 ξ
  set f1' := fderiv ℝ f1 ξ
  have d1 : HasFDerivAt (fun η => ramp (f0 η - c1)) (smoothStep (f0 ξ - c1) • f0') ξ :=
    (hasDerivAt_ramp hR _).comp_hasFDerivAt ξ (e0.sub_const c1)
  have d2 : HasFDerivAt (fun η => ramp (c2 - f0 η)) (smoothStep (c2 - f0 ξ) • (-f0')) ξ :=
    (hasDerivAt_ramp hR _).comp_hasFDerivAt ξ (e0.const_sub c2)
  have d3 : HasFDerivAt (fun η => ramp (f1 η - c3)) (smoothStep (f1 ξ - c3) • f1') ξ :=
    (hasDerivAt_ramp hR _).comp_hasFDerivAt ξ (e1.sub_const c3)
  set F : RealFourSpace → ℝ := fun η => (ramp (f0 η - c1) + ramp (c2 - f0 η) + ramp (f1 η - c3)) / C with hFdef
  set G : RealFourSpace →L[ℝ] ℝ := smoothStep (f0 ξ - c1) • f0' + smoothStep (c2 - f0 ξ) • (-f0') + smoothStep (f1 ξ - c3) • f1'
  have hF : HasFDerivAt F (C⁻¹ • G) ξ := by
    refine (((d1.add d2).add d3).mul_const C⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun η => ?_)
    simp only [hFdef, div_eq_mul_inv, Pi.add_apply]
  have hCap : HasDerivAt (softCap R) (deriv (softCap R) (F ξ)) (F ξ) :=
    (((hR.cap_properties R).1.differentiable (by simp)) _).hasDerivAt
  have hT := (hasFDerivAt_const (R + 2) ξ).sub (hCap.comp_hasFDerivAt ξ hF)
  have hfun : (fun η => R + 2 - softCap R ((ramp (f0 η - c1) + ramp (c2 - f0 η) + ramp (f1 η - c3)) / C)) =
      (fun η => R + 2) - softCap R ∘ F := rfl
  rw [hfun, hT.fderiv]
  have hd := (hR.cap_properties R).2.2 (F ξ)
  have hdab : |deriv (softCap R) (F ξ)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hd.2.2.2.2.2.1, hd.2.2.2.2.2.2]
  have hG : ‖G‖ ≤ 3 / 10 ^ 6 := by
    calc ‖G‖ ≤ ‖smoothStep (f0 ξ - c1) • f0'‖ + ‖smoothStep (c2 - f0 ξ) • (-f0')‖ + ‖smoothStep (f1 ξ - c3) • f1'‖ :=
          norm_add₃_le
      _ ≤ 1 * (1 / 10 ^ 6) + 1 * (1 / 10 ^ 6) + 1 * (1 / 10 ^ 6) := by
          rw [norm_smul, norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
            Real.norm_eq_abs]
          gcongr <;> first | exact abs_smoothStep_le_one _
      _ = 3 / 10 ^ 6 := by norm_num
  have hC0 : 0 < C := by linarith
  rw [zero_sub, norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 hC0)]
  calc |deriv (softCap R) (F ξ)| * (C⁻¹ * ‖G‖) ≤ 1 * (C⁻¹ * (3 / 10 ^ 6)) := by
        gcongr
    _ ≤ (4 * C)⁻¹ := by
        rw [mul_inv, one_mul, mul_comm]; gcongr; norm_num

theorem capRadius_add_seven_le_rampedLogDistance (hR : CutoffFunctionProperties) (a : DeformationData) (C₁ : ℝ) (ok : a.IsAdmissible C₁) (hL0 : 0 < a.depth)
    (hL : a.constant * (a.capRadius + 7) + 1 + Real.log (2 * 10 ^ 7) ≤ 3 / 4 * Real.log a.depth) (y : RealFourSpace)
    (hy : a.depth / (2 * 10 ^ 7) < logConformalFactor a.constantData.constants a.constantData.gluing y) : a.capRadius + 7 ≤ a.rampedLogDistance y := by
  obtain ⟨-, -, hC, -, -, -, -, hA, -, -⟩ := ok.constant_bounds
  have hApos : 0 < a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing y := by
    have : 0 < a.depth / (2 * 10 ^ 7) := by positivity
    linarith
  have hu1 : a.constant * (a.capRadius + 7) + 1 / 2 ≤ Real.log ((a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing y) / a.depth ^ (1 / 4 : ℝ)) := by
    rw [Real.log_div hApos.ne' (Real.rpow_pos_of_pos hL0 _).ne', Real.log_rpow hL0]
    have h1 : Real.log (a.depth / (2 * 10 ^ 7)) ≤ Real.log (a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing y) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_div hL0.ne' (by norm_num)] at h1
    norm_num at h1 hL ⊢
    linarith
  have r1 := (hR.ramp_values (Real.log ((a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing y) / a.depth ^ (1 / 4 : ℝ)))).2.2.2.2.1
  have r2 := (hR.ramp_values (Real.log (a.depth ^ (1 / 10 : ℝ) / (a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing y)))).2.2.2.1
  have r3 := (hR.ramp_values (Real.log ((a.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate y)) / a.depthThreshold))).2.2.2.1
  unfold DeformationData.rampedLogDistance
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem norm_fderiv_initialTimeFunction_comp_le (hR : CutoffFunctionProperties) (a : DeformationData) (C₁ : ℝ) (ok : a.IsAdmissible C₁) (hO : SmallOscillationOnCharts a) (hT : DepthMapProperties a)
    (hL0 : 0 < a.depth) (hL : a.constant * (a.capRadius + 7) + 1 + Real.log (2 * 10 ^ 7) ≤ 3 / 4 * Real.log a.depth) :
    ∀ s x φ φ', IsSmoothLiftedChart a s x φ φ' → ∀ ξ ∈ ball (0 : RealFourSpace) 1,
      ‖fderiv ℝ (a.initialTimeFunction ∘ φ') ξ‖ ≤ (4 * a.constant)⁻¹ := by
  rintro s x φ φ' ⟨-, ⟨kv, e', hQ⟩, -, hsm, hmap, hΘ⟩ ξ hξ
  obtain ⟨hCB, -, hC, -, -, -, -, hA, -, -⟩ := ok.constant_bounds
  have hball : ball (0 : RealFourSpace) 1 ∈ 𝓝 ξ := isOpen_ball.mem_nhds hξ
  have hcont : ContinuousAt (fun η => logConformalFactor a.constantData.constants a.constantData.gluing (φ' η)) ξ := by
    have hh : ContinuousOn (fun η => piecewiseDepth a.constantData.constants a.constantData.gluing (secondComplexCoordinate (φ' η))) (ball 0 1) :=
      ok.lowest_order_estimate.2.2.1.continuousOn.comp (continuous_secondComplexCoord.comp_continuousOn hsm.continuousOn)
        (fun η hη => (hmap hη).1.1)
    have c0 : Continuous (fun x : RealFourSpace => x 0) := by fun_prop
    exact (hh.sub (c0.comp_continuousOn hsm.continuousOn)).continuousAt hball
  by_cases hc : logConformalFactor a.constantData.constants a.constantData.gluing (φ' ξ) < a.depth / 10 ^ 7
  · have hev : ∀ᶠ η in 𝓝 ξ, η ∈ ball (0 : RealFourSpace) 1 ∧ logConformalFactor a.constantData.constants a.constantData.gluing (φ' η) < a.depth / 10 ^ 7 :=
      Filter.inter_mem hball (hcont.eventually (gt_mem_nhds hc))
    have hLam := hQ.2.2.2.2.2.2.2.2.2.1
    have hB2 : 0 < a.depthThreshold := by unfold DeformationData.depthThreshold; linarith
    have heq : a.initialTimeFunction ∘ φ' =ᶠ[𝓝 ξ] fun η => a.capRadius + 2 - softCap a.capRadius
        ((ramp ((a.constantData.logScales (DeformationData.widthParameter s) 0 ∘ φ) η - Real.log (a.depth ^ (1 / 4 : ℝ))) +
          ramp (Real.log (a.depth ^ (1 / 10 : ℝ)) - (a.constantData.logScales (DeformationData.widthParameter s) 0 ∘ φ) η) +
          ramp ((a.constantData.logScales (DeformationData.widthParameter s) 1 ∘ φ) η - Real.log a.depthThreshold)) / a.constant) := by
      filter_upwards [hev] with η ⟨hη, hlt⟩
      have hah := ((hT s).1 _ (hmap hη)).2.2.2.1 (Or.inl hlt.le)
      rw [hΘ η hη] at hah
      obtain ⟨-, hpos, hbe, -⟩ := hO _ _ _ _ _ _ hQ η hη
      have hbe' : 0 < a.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate (φ η)) := hbe
      have hz : secondComplexCoordinate (φ' η) = secondComplexCoordinate (φ η) := by rw [← hΘ η hη]; rfl
      simp only [Function.comp_apply, DeformationData.initialTimeFunction, DeformationData.rampedLogDistance, ← hah, hz]
      rw [Real.log_div hpos.ne' (Real.rpow_pos_of_pos hL0 _).ne',
        Real.log_div (Real.rpow_pos_of_pos hL0 _).ne' hpos.ne', Real.log_div hbe'.ne' hB2.ne']
      rfl
    rw [heq.fderiv_eq]
    have d i : DifferentiableAt ℝ (a.constantData.logScales (DeformationData.widthParameter s) i ∘ φ) ξ :=
      ((hLam i).1.contDiffAt hball).differentiableAt (by simp)
    exact norm_fderiv_softCap_ramp_le hR a.capRadius a.constant _ _ _ hC _ _ ξ (d 0) (d 1) ((hLam 0).2.2 ξ hξ) ((hLam 1).2.2 ξ hξ)
  · push Not at hc
    have hlt : a.depth / (2 * 10 ^ 7) < logConformalFactor a.constantData.constants a.constantData.gluing (φ' ξ) := by
      have e1 : a.depth / (2 * 10 ^ 7) = (a.depth / 10 ^ 7) / 2 := by ring
      have e2 : 0 < a.depth / 10 ^ 7 := by positivity
      linarith
    have hev := hcont.eventually (lt_mem_nhds hlt)
    have heq : a.initialTimeFunction ∘ φ' =ᶠ[𝓝 ξ] fun _ => a.capRadius + 2 - (a.capRadius + 13 / 2) := by
      filter_upwards [hev] with η hη
      show a.capRadius + 2 - softCap a.capRadius (a.rampedLogDistance (φ' η)) = _
      rw [((hR.cap_properties a.capRadius).2.2 (a.rampedLogDistance (φ' η))).2.1 (capRadius_add_seven_le_rampedLogDistance hR a C₁ ok hL0 hL _ hη)]
    rw [heq.fderiv_eq, fderiv_const_apply, norm_zero]
    exact inv_nonneg.2 (by linarith)

end InitialTimeFunctionGradient

theorem initialTimeGradientSmall_of_fact [Fact SmallOscillationOnChartsHolds] [Fact CutoffFunctionProperties] [Fact GeometricChartPropertiesHold] : InitialTimeGradientSmall := by
  have hN := HoldsForAdmissibleData.of_eventually_large (N := fun _ _ _ _ C _ R _ _ _ _ L =>
      0 < L ∧ C * (R + 7) + 1 + Real.log (2 * 10 ^ 7) ≤ 3 / 4 * Real.log L)
    (fun _ _ _ _ C _ R _ _ _ => Eventually.of_forall fun _ => by
      filter_upwards [eventually_gt_atTop 0, Real.tendsto_log_atTop.eventually_ge_atTop
        (4 / 3 * (C * (R + 7) + 1 + Real.log (2 * 10 ^ 7)))] with L h1 h2
      exact ⟨h1, by linarith⟩)
  have h1 := HoldsForAdmissibleData.and_const (P := SmallOscillationOnCharts) (Q := DepthMapProperties) (Fact.out : SmallOscillationOnChartsHolds) (Fact.out : GeometricChartPropertiesHold)
  have h2 := HoldsForAdmissibleData.and_const (P := fun a => SmallOscillationOnCharts a ∧ DepthMapProperties a) (Q := fun a => ∃ C₁, a.IsAdmissible C₁ ∧ 0 < a.depth ∧
    a.constant * (a.capRadius + 7) + 1 + Real.log (2 * 10 ^ 7) ≤ 3 / 4 * Real.log a.depth) h1 hN
  exact h2.mono fun a _ C₁ _ ok ⟨⟨hO, hT⟩, _, _, hL0, hL⟩ =>
    InitialTimeFunctionGradient.norm_fderiv_initialTimeFunction_comp_le Fact.out a C₁ ok hO hT hL0 hL

instance instFactInitialTimeGradientSmall [Fact SmallOscillationOnChartsHolds] [Fact CutoffFunctionProperties] [Fact GeometricChartPropertiesHold] : Fact InitialTimeGradientSmall :=
  ⟨initialTimeGradientSmall_of_fact⟩

end MonopoleEquations.BubbleGluing
