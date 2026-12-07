import MonopoleEquations.RadialAndCylinderGauges.InterpolatedWarpedMetricDerivBounds
open scoped ContDiff Topology
open Filter InnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace InterpolatedWarpedMetric
open PlanarFieldEquations

theorem abs_scalarCurvature_expr_le {e S Pp Qq U P Q W B : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hW : 1 ≤ W) (hS : |S| ≤ B) (hPp : |Pp| ≤ B) (hQq : |Qq| ≤ B) (hU : |U| ≤ B) :
    |e * (-2 * S - 2 * Pp / P - 2 * Qq / Q - 2 * U / W)| ≤ 8 * B := by
  have d1 : |Pp / P| ≤ B := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < P)]
    exact (div_le_self (abs_nonneg _) hP).trans hPp
  have d2 : |Qq / Q| ≤ B := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < Q)]
    exact (div_le_self (abs_nonneg _) hQ).trans hQq
  have d3 : |U / W| ≤ B := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < W)]
    exact (div_le_self (abs_nonneg _) hW).trans hU
  have hX : |-2 * S - 2 * Pp / P - 2 * Qq / Q - 2 * U / W| ≤ 8 * B := by
    simp only [mul_div_assoc]
    have := abs_le.mp hS; have := abs_le.mp d1; have := abs_le.mp d2; have := abs_le.mp d3
    rw [abs_le]; constructor <;> linarith
  rw [abs_mul, abs_of_nonneg he0]
  calc e * |-2 * S - 2 * Pp / P - 2 * Qq / Q - 2 * U / W|
      ≤ 1 * |-2 * S - 2 * Pp / P - 2 * Qq / Q - 2 * U / W| :=
        mul_le_mul_of_nonneg_right he1 (abs_nonneg _)
    _ ≤ 8 * B := by linarith

theorem sum_second_derivAlong_eq_zero_of_harmonicAt {f : ℂ → ℝ} {z : ℂ} (h : HarmonicAt f z) : derivAlongReal (derivAlongReal f) z + derivAlongImag (derivAlongImag f) z = 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (h.1.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdiff : ∀ v : ℂ, fderiv ℝ (fun w => fderiv ℝ f w v) z v = fderiv ℝ (fderiv ℝ f) z v v := by
    intro v
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have h2 := h.2.self_of_nhds
  rw [laplacian_eq_iteratedFDeriv_complexPlane] at h2
  simp only [iteratedFDeriv_two_apply] at h2
  show fderiv ℝ (fun w => fderiv ℝ f w 1) z 1 + fderiv ℝ (fun w => fderiv ℝ f w Complex.I) z Complex.I = 0
  rw [hdiff, hdiff]
  simpa using h2

theorem derivAlongReal_comp_re {g : ℝ → ℝ} (hg : Differentiable ℝ g) : derivAlongReal (fun z : ℂ => g z.re) = fun w => deriv g w.re :=
  funext (derivAlongReal_comp_re_apply hg)
theorem derivAlongImag_comp_re {g : ℝ → ℝ} (hg : Differentiable ℝ g) : derivAlongImag (fun z : ℂ => g z.re) = fun _ => 0 :=
  funext (derivAlongImag_comp_re_apply hg)
theorem derivAlongReal_comp_im {g : ℝ → ℝ} (hg : Differentiable ℝ g) : derivAlongReal (fun z : ℂ => g z.im) = fun _ => 0 :=
  funext (derivAlongReal_comp_im_apply hg)
theorem derivAlongImag_comp_im {g : ℝ → ℝ} (hg : Differentiable ℝ g) : derivAlongImag (fun z : ℂ => g z.im) = fun w => deriv g w.im :=
  funext (derivAlongImag_comp_im_apply hg)

theorem cosh_le_cosh_one_of_abs_le_one {x : ℝ} (h : |x| ≤ 1) : Real.cosh x ≤ Real.cosh 1 :=
  Real.cosh_le_cosh.mpr (by rw [abs_one]; exact h)

section
variable [Fact WarpedCurvatureDivergenceFormulas]

theorem scalarCurvature_congr_of_eventuallyEq {m m' : WarpedMetric} {U U' : Set ℂ} (hm : m.IsSmoothPositiveOn U) (hm' : m'.IsSmoothPositiveOn U') {z : ℂ} (hz : z ∈ U)
    (hz' : z ∈ U') (hσ : m.logConformalFactor =ᶠ[𝓝 z] m'.logConformalFactor) (hP : m.firstFiberWarp =ᶠ[𝓝 z] m'.firstFiberWarp) (hQ : m.secondFiberWarp =ᶠ[𝓝 z] m'.secondFiberWarp) :
    m.scalarCurvature z = m'.scalarCurvature z := by
  rw [((Fact.out : WarpedCurvatureDivergenceFormulas) m U hm z hz).1, ((Fact.out : WarpedCurvatureDivergenceFormulas) m' U' hm' z hz').1]
  simp only [WarpedMetric.fiberWarpProduct]
  rw [derivAlongReal_congr_of_eventuallyEq (derivAlongReal_eventuallyEq hσ), derivAlongImag_congr_of_eventuallyEq (derivAlongImag_eventuallyEq hσ), derivAlongReal_congr_of_eventuallyEq (derivAlongReal_eventuallyEq hP), derivAlongImag_congr_of_eventuallyEq (derivAlongImag_eventuallyEq hP),
    derivAlongReal_congr_of_eventuallyEq (derivAlongReal_eventuallyEq hQ), derivAlongImag_congr_of_eventuallyEq (derivAlongImag_eventuallyEq hQ), derivAlongReal_congr_of_eventuallyEq hP, derivAlongReal_congr_of_eventuallyEq hQ, derivAlongImag_congr_of_eventuallyEq hP, derivAlongImag_congr_of_eventuallyEq hQ,
    hσ.self_of_nhds, hP.self_of_nhds, hQ.self_of_nhds]

theorem scalarCurvature_hyperbolicPlaneProductMetric (z : ℂ) : hyperbolicPlaneProductMetric.scalarCurvature z = -4 := by
  rw [((Fact.out : WarpedCurvatureDivergenceFormulas) hyperbolicPlaneProductMetric Set.univ hyperbolicPlaneProductMetric_isSmoothPositiveOn_univ z trivial).1]
  have e1 : derivAlongReal (fun z : ℂ => Real.cosh z.re) = fun w => Real.sinh w.re := by
    rw [derivAlongReal_comp_re Real.differentiable_cosh, Real.deriv_cosh]
  have e2 : derivAlongReal (fun z : ℂ => Real.sinh z.re) = fun w => Real.cosh w.re := by
    rw [derivAlongReal_comp_re Real.differentiable_sinh, Real.deriv_sinh]
  have e3 : derivAlongImag (fun z : ℂ => Real.sinh z.im) = fun w => Real.cosh w.im := by
    rw [derivAlongImag_comp_im Real.differentiable_sinh, Real.deriv_sinh]
  have e4 : derivAlongImag (fun z : ℂ => Real.cosh z.im) = fun w => Real.sinh w.im := by
    rw [derivAlongImag_comp_im Real.differentiable_cosh, Real.deriv_cosh]
  have e5 := derivAlongImag_comp_re Real.differentiable_cosh
  have e6 := derivAlongReal_comp_im Real.differentiable_cosh
  have hc1 := (Real.cosh_pos z.re).ne'
  have hc2 := (Real.cosh_pos z.im).ne'
  simp only [hyperbolicPlaneProductMetric, WarpedMetric.fiberWarpProduct, e1, e2, e3, e4, e5, e6, derivAlongReal_const, derivAlongImag_const, mul_zero, Real.exp_zero]
  field_simp
  ring

theorem scalarCurvature_warpedMetric_of_one_lt_norm {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : 1 < ‖z‖) : (warpedMetric τ).scalarCurvature z = -4 := by
  have hz0 : z ∈ puncturedPlane := Set.mem_compl_singleton_iff.mpr (by rintro rfl; simp at hz; linarith)
  rw [scalarCurvature_congr_of_eventuallyEq (warpedMetric_isSmoothPositiveOn_puncturedPlane hτ) hyperbolicPlaneProductMetric_isSmoothPositiveOn_univ hz0 trivial (logConformalFactor_eventuallyEq_zero_of_one_lt_norm τ hz), scalarCurvature_hyperbolicPlaneProductMetric]
  · filter_upwards [eventually_lt_norm hz] with w hw using firstFiberWarp_eq_cosh_of_one_le_norm τ hw.le
  · filter_upwards [eventually_lt_norm hz] with w hw using secondFiberWarp_eq_cosh_of_one_le_norm τ hw.le

theorem abs_scalarCurvature_warpedMetric_le_of_norm_lt_half {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) {z : ℂ} (hz : z ≠ 0) (h2 : ‖z‖ < 1 / 2) :
    |(warpedMetric τ).scalarCurvature z| ≤ 8 * Real.cosh 1 := by
  have hzO : z ∈ puncturedPlane := Set.mem_compl_singleton_iff.mpr hz
  rw [((Fact.out : WarpedCurvatureDivergenceFormulas) (warpedMetric τ) puncturedPlane (warpedMetric_isSmoothPositiveOn_puncturedPlane hτ) z hzO).1]
  have hσev : (warpedMetric τ).logConformalFactor =ᶠ[𝓝 z] fun w => (coneExponent τ - 1) * Real.log ‖w‖ := by
    filter_upwards [eventually_norm_lt h2] with w hw using logConformalFactor_eq_of_norm_le_half τ hw.le
  have hPev : (warpedMetric τ).firstFiberWarp =ᶠ[𝓝 z] fun w => 1 + τ * (Real.cosh w.re - 1) := by
    filter_upwards [eventually_norm_lt h2] with w hw using firstFiberWarp_eq_of_norm_le_half τ hw.le
  have hQev : (warpedMetric τ).secondFiberWarp =ᶠ[𝓝 z] fun w => 1 + τ * (Real.cosh w.im - 1) := by
    filter_upwards [eventually_norm_lt h2] with w hw using secondFiberWarp_eq_of_norm_le_half τ hw.le
  have hh : HarmonicAt (fun w : ℂ => (coneExponent τ - 1) * Real.log ‖w‖) z := by
    have := (AnalyticAt.harmonicAt_log_norm (f := id) analyticAt_id hz).const_smul (c := coneExponent τ - 1)
    convert this using 1
    funext w; simp
  have hS : derivAlongReal (derivAlongReal (warpedMetric τ).logConformalFactor) z + derivAlongImag (derivAlongImag (warpedMetric τ).logConformalFactor) z = 0 := by
    rw [derivAlongReal_congr_of_eventuallyEq (derivAlongReal_eventuallyEq hσev), derivAlongImag_congr_of_eventuallyEq (derivAlongImag_eventuallyEq hσev)]; exact sum_second_derivAlong_eq_zero_of_harmonicAt hh
  have hgd : Differentiable ℝ (fun x : ℝ => 1 + τ * (Real.cosh x - 1)) :=
    (differentiable_const _).add ((Real.differentiable_cosh.sub_const 1).const_mul τ)
  have hg' : deriv (fun x : ℝ => 1 + τ * (Real.cosh x - 1)) = fun x => τ * Real.sinh x := by
    funext x; exact (((Real.hasDerivAt_cosh x).sub_const 1).const_mul τ).const_add 1 |>.deriv
  have h2d : Differentiable ℝ (fun x : ℝ => τ * Real.sinh x) := Real.differentiable_sinh.const_mul τ
  have h2' : deriv (fun x : ℝ => τ * Real.sinh x) = fun x => τ * Real.cosh x := by
    funext x; exact ((Real.hasDerivAt_sinh x).const_mul τ).deriv
  have k1 : derivAlongReal (fun w : ℂ => 1 + τ * (Real.cosh w.re - 1)) = fun w => τ * Real.sinh w.re := by
    rw [derivAlongReal_comp_re (g := fun x : ℝ => 1 + τ * (Real.cosh x - 1)) hgd, hg']
  have k2 : derivAlongImag (fun w : ℂ => 1 + τ * (Real.cosh w.re - 1)) = fun _ => 0 :=
    derivAlongImag_comp_re (g := fun x : ℝ => 1 + τ * (Real.cosh x - 1)) hgd
  have k3 : derivAlongReal (fun w : ℂ => 1 + τ * (Real.cosh w.im - 1)) = fun _ => 0 :=
    derivAlongReal_comp_im (g := fun x : ℝ => 1 + τ * (Real.cosh x - 1)) hgd
  have k4 : derivAlongImag (fun w : ℂ => 1 + τ * (Real.cosh w.im - 1)) = fun w => τ * Real.sinh w.im := by
    rw [derivAlongImag_comp_im (g := fun x : ℝ => 1 + τ * (Real.cosh x - 1)) hgd, hg']
  have k5 : derivAlongReal (fun w : ℂ => τ * Real.sinh w.re) = fun w => τ * Real.cosh w.re := by
    rw [derivAlongReal_comp_re (g := fun x : ℝ => τ * Real.sinh x) h2d, h2']
  have k6 : derivAlongImag (fun w : ℂ => τ * Real.sinh w.im) = fun w => τ * Real.cosh w.im := by
    rw [derivAlongImag_comp_im (g := fun x : ℝ => τ * Real.sinh x) h2d, h2']
  have eP1 : derivAlongReal (derivAlongReal (warpedMetric τ).firstFiberWarp) z = τ * Real.cosh z.re := by
    rw [derivAlongReal_congr_of_eventuallyEq (derivAlongReal_eventuallyEq hPev), k1, k5]
  have eP₂ : derivAlongImag (derivAlongImag (warpedMetric τ).firstFiberWarp) z = 0 := by rw [derivAlongImag_congr_of_eventuallyEq (derivAlongImag_eventuallyEq hPev), k2, derivAlongImag_const]
  have eQ1 : derivAlongReal (derivAlongReal (warpedMetric τ).secondFiberWarp) z = 0 := by rw [derivAlongReal_congr_of_eventuallyEq (derivAlongReal_eventuallyEq hQev), k3, derivAlongReal_const]
  have eQ2 : derivAlongImag (derivAlongImag (warpedMetric τ).secondFiberWarp) z = τ * Real.cosh z.im := by
    rw [derivAlongImag_congr_of_eventuallyEq (derivAlongImag_eventuallyEq hQev), k4, k6]
  have eP3 : derivAlongReal (warpedMetric τ).firstFiberWarp z = τ * Real.sinh z.re := by rw [derivAlongReal_congr_of_eventuallyEq hPev, k1]
  have eP4 : derivAlongImag (warpedMetric τ).firstFiberWarp z = 0 := by rw [derivAlongImag_congr_of_eventuallyEq hPev, k2]
  have eQ3 : derivAlongReal (warpedMetric τ).secondFiberWarp z = 0 := by rw [derivAlongReal_congr_of_eventuallyEq hQev, k3]
  have eQ4 : derivAlongImag (warpedMetric τ).secondFiberWarp z = τ * Real.sinh z.im := by rw [derivAlongImag_congr_of_eventuallyEq hQev, k4]
  rw [hS, eP1, eP₂, eQ1, eQ2, eP3, eP4, eQ3, eQ4]
  have hc0 := Real.cosh_pos 1
  have hre := cosh_le_cosh_one_of_abs_le_one ((Complex.abs_re_le_norm z).trans (by linarith))
  have him := cosh_le_cosh_one_of_abs_le_one ((Complex.abs_im_le_norm z).trans (by linarith))
  have cr := Real.cosh_pos z.re
  have ci := Real.cosh_pos z.im
  obtain ⟨t0, t1⟩ := hτ
  refine abs_scalarCurvature_expr_le (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith [warpedMetric_logConformalFactor_nonneg ⟨t0, t1⟩ z])) (one_le_firstFiberWarp ⟨t0, t1⟩ z) (one_le_secondFiberWarp ⟨t0, t1⟩ z)
    (one_le_fiberWarpProduct ⟨t0, t1⟩ z) ?_ ?_ ?_ ?_
  · simp; linarith
  · rw [add_zero, abs_of_nonneg (by positivity)]; nlinarith
  · rw [zero_add, abs_of_nonneg (by positivity)]; nlinarith
  · simp; linarith

def curvatureTermsAbsSum (p : ℝ × ℂ) : ℝ :=
  |derivAlongReal (derivAlongReal fun w => coneExponentLogWeight (p.1, w)) p.2| + |derivAlongImag (derivAlongImag fun w => coneExponentLogWeight (p.1, w)) p.2| +
  |derivAlongReal (derivAlongReal fun w => interpolatedCoshRe (p.1, w)) p.2| + |derivAlongImag (derivAlongImag fun w => interpolatedCoshRe (p.1, w)) p.2| +
  |derivAlongReal (derivAlongReal fun w => interpolatedCoshIm (p.1, w)) p.2| + |derivAlongImag (derivAlongImag fun w => interpolatedCoshIm (p.1, w)) p.2| +
  |derivAlongReal (fun w => interpolatedCoshRe (p.1, w)) p.2| * |derivAlongReal (fun w => interpolatedCoshIm (p.1, w)) p.2| +
  |derivAlongImag (fun w => interpolatedCoshRe (p.1, w)) p.2| * |derivAlongImag (fun w => interpolatedCoshIm (p.1, w)) p.2|

theorem continuous_curvatureTermsAbsSum : Continuous curvatureTermsAbsSum := by
  have c1 : Continuous fun p : ℝ × ℂ => derivAlongReal (derivAlongReal fun w => coneExponentLogWeight (p.1, w)) p.2 := (contDiff_derivAlongReal_slice (contDiff_derivAlongReal_slice contDiff_coneExponentLogWeight)).continuous
  have c2 : Continuous fun p : ℝ × ℂ => derivAlongImag (derivAlongImag fun w => coneExponentLogWeight (p.1, w)) p.2 := (contDiff_derivAlongImag_slice (contDiff_derivAlongImag_slice contDiff_coneExponentLogWeight)).continuous
  have c3 : Continuous fun p : ℝ × ℂ => derivAlongReal (derivAlongReal fun w => interpolatedCoshRe (p.1, w)) p.2 := (contDiff_derivAlongReal_slice (contDiff_derivAlongReal_slice contDiff_interpolatedCoshRe)).continuous
  have c4 : Continuous fun p : ℝ × ℂ => derivAlongImag (derivAlongImag fun w => interpolatedCoshRe (p.1, w)) p.2 := (contDiff_derivAlongImag_slice (contDiff_derivAlongImag_slice contDiff_interpolatedCoshRe)).continuous
  have c5 : Continuous fun p : ℝ × ℂ => derivAlongReal (derivAlongReal fun w => interpolatedCoshIm (p.1, w)) p.2 := (contDiff_derivAlongReal_slice (contDiff_derivAlongReal_slice contDiff_interpolatedCoshIm)).continuous
  have c6 : Continuous fun p : ℝ × ℂ => derivAlongImag (derivAlongImag fun w => interpolatedCoshIm (p.1, w)) p.2 := (contDiff_derivAlongImag_slice (contDiff_derivAlongImag_slice contDiff_interpolatedCoshIm)).continuous
  have c7 : Continuous fun p : ℝ × ℂ => derivAlongReal (fun w => interpolatedCoshRe (p.1, w)) p.2 := (contDiff_derivAlongReal_slice contDiff_interpolatedCoshRe).continuous
  have c8 : Continuous fun p : ℝ × ℂ => derivAlongReal (fun w => interpolatedCoshIm (p.1, w)) p.2 := (contDiff_derivAlongReal_slice contDiff_interpolatedCoshIm).continuous
  have c9 : Continuous fun p : ℝ × ℂ => derivAlongImag (fun w => interpolatedCoshRe (p.1, w)) p.2 := (contDiff_derivAlongImag_slice contDiff_interpolatedCoshRe).continuous
  have c10 : Continuous fun p : ℝ × ℂ => derivAlongImag (fun w => interpolatedCoshIm (p.1, w)) p.2 := (contDiff_derivAlongImag_slice contDiff_interpolatedCoshIm).continuous
  unfold curvatureTermsAbsSum
  exact ((((((c1.abs.add c2.abs).add c3.abs).add c4.abs).add c5.abs).add c6.abs).add
    (c7.abs.mul c8.abs)).add (c9.abs.mul c10.abs)

theorem exists_scalarCurvature_bound_of_mem_annulus : ∃ B, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 2 →
    |(warpedMetric τ).scalarCurvature z| ≤ 8 * B := by
  obtain ⟨B, hB⟩ := isCompact_Icc_prod_closedBall.exists_bound_of_continuousOn continuous_curvatureTermsAbsSum.continuousOn
  refine ⟨B, fun τ hτ z h1 h2 => ?_⟩
  have hz0 : z ∈ puncturedPlane := Set.mem_compl_singleton_iff.mpr (by rintro rfl; simp at h1; linarith)
  have hp : ((τ, z) : ℝ × ℂ) ∈ Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : ℂ) 2 := ⟨hτ, by simpa using h2⟩
  have hs : curvatureTermsAbsSum (τ, z) ≤ B := (le_abs_self _).trans (by simpa using hB _ hp)
  have h10 : 1 / 10 < ‖z‖ := by linarith
  rw [((Fact.out : WarpedCurvatureDivergenceFormulas) (warpedMetric τ) puncturedPlane (warpedMetric_isSmoothPositiveOn_puncturedPlane hτ) z hz0).1, derivAlongReal_congr_of_eventuallyEq (derivAlongReal_eventuallyEq (logConformalFactor_eventuallyEq τ h10)),
    derivAlongImag_congr_of_eventuallyEq (derivAlongImag_eventuallyEq (logConformalFactor_eventuallyEq τ h10)), show (warpedMetric τ).firstFiberWarp = fun w => interpolatedCoshRe (τ, w) from rfl,
    show (warpedMetric τ).secondFiberWarp = fun w => interpolatedCoshIm (τ, w) from rfl]
  dsimp only [curvatureTermsAbsSum] at hs
  refine abs_scalarCurvature_expr_le (Real.exp_pos _).le
    (Real.exp_le_one_iff.mpr (by linarith [warpedMetric_logConformalFactor_nonneg hτ z])) (one_le_firstFiberWarp hτ z) (one_le_secondFiberWarp hτ z)
    (one_le_fiberWarpProduct hτ z) ?_ ?_ ?_ ?_
  all_goals
    have := abs_nonneg (derivAlongReal (derivAlongReal fun w => coneExponentLogWeight (τ, w)) z)
    have := abs_nonneg (derivAlongImag (derivAlongImag fun w => coneExponentLogWeight (τ, w)) z)
    have := abs_nonneg (derivAlongReal (derivAlongReal fun w => interpolatedCoshRe (τ, w)) z)
    have := abs_nonneg (derivAlongImag (derivAlongImag fun w => interpolatedCoshRe (τ, w)) z)
    have := abs_nonneg (derivAlongReal (derivAlongReal fun w => interpolatedCoshIm (τ, w)) z)
    have := abs_nonneg (derivAlongImag (derivAlongImag fun w => interpolatedCoshIm (τ, w)) z)
    have := mul_nonneg (abs_nonneg (derivAlongReal (fun w => interpolatedCoshRe (τ, w)) z)) (abs_nonneg (derivAlongReal (fun w => interpolatedCoshIm (τ, w)) z))
    have := mul_nonneg (abs_nonneg (derivAlongImag (fun w => interpolatedCoshRe (τ, w)) z)) (abs_nonneg (derivAlongImag (fun w => interpolatedCoshIm (τ, w)) z))
  · exact (abs_add_le _ _).trans (by linarith)
  · exact (abs_add_le _ _).trans (by linarith)
  · exact (abs_add_le _ _).trans (by linarith)
  · exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; linarith)

theorem exists_uniform_scalarCurvature_bound_puncturedPlane : ∃ S : ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ puncturedPlane,
    |(warpedMetric τ).scalarCurvature z| ≤ S ∧ coshWeight z ≤ S * (warpedMetric τ).fiberWarpProduct z := by
  obtain ⟨B, hB⟩ := exists_scalarCurvature_bound_of_mem_annulus
  have hc1 := Real.one_le_cosh 1
  have a := le_abs_self B
  have a' := abs_nonneg B
  refine ⟨8 * Real.cosh 1 + 8 * |B| + 4 + Real.cosh 1 ^ 2, fun τ hτ z hz => ⟨?_, ?_⟩⟩
  · have hz0 : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
    rcases lt_or_ge ‖z‖ (1 / 2) with h | h
    · have := abs_scalarCurvature_warpedMetric_le_of_norm_lt_half hτ hz0 h; nlinarith
    · rcases le_or_gt ‖z‖ 1 with h' | h'
      · have := hB τ hτ z h (by linarith); nlinarith
      · rw [scalarCurvature_warpedMetric_of_one_lt_norm hτ h']; norm_num; nlinarith
  · have hW := one_le_fiberWarpProduct hτ z
    by_cases h : ‖z‖ ≤ 1
    · have hre := cosh_le_cosh_one_of_abs_le_one ((Complex.abs_re_le_norm z).trans h)
      have him := cosh_le_cosh_one_of_abs_le_one ((Complex.abs_im_le_norm z).trans h)
      have h1 : coshWeight z ≤ Real.cosh 1 ^ 2 := by
        unfold coshWeight; rw [sq]; exact mul_le_mul hre him (Real.cosh_pos _).le (by linarith)
      nlinarith
    · push Not at h
      have e : (warpedMetric τ).fiberWarpProduct z = coshWeight z := by
        show (warpedMetric τ).firstFiberWarp z * (warpedMetric τ).secondFiberWarp z = _
        rw [firstFiberWarp_eq_cosh_of_one_le_norm τ h.le, secondFiberWarp_eq_cosh_of_one_le_norm τ h.le]; rfl
      rw [e] at hW ⊢
      nlinarith

end
end InterpolatedWarpedMetric
end MonopoleEquations
