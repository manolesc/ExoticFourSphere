import MonopoleEquations.NeckMetricEstimates.ScaledChart
import MonopoleEquations.NeckMetricEstimates.FrameAndBoundCalculus
import MonopoleEquations.NeckMetricEstimates.ChartFibreMultiplicity
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace ChartMultiplicity
open HolomorphicMapRealForm

theorem secondComplexCoord_apply (v : RealFourSpace) : secondComplexCoord v = (realFourSpaceToComplexPair v).2 := by
  apply Complex.ext <;> simp [secondComplexCoord, realFourSpaceToComplexPair, piLpProj]

theorem hasDerivAt_arsinhTanHalf (l s : ℝ) (hc : 0 < Real.cos (l * s / 2)) :
    HasDerivAt (BubblingData.arsinhTanHalf l) (l / 2 / Real.cos (l * s / 2)) s := by
  have h1 : HasDerivAt (fun t => l * t / 2) (l / 2) s := by
    simpa using ((hasDerivAt_id s).const_mul l).div_const 2
  have h2 := (Real.hasDerivAt_tan hc.ne').comp s h1
  have h3 := (Real.hasDerivAt_arsinh _).comp s h2
  simp only [Function.comp_def] at h3
  refine h3.congr_deriv ?_
  have e : 1 + Real.tan (l * s / 2) ^ 2 = ((Real.cos (l * s / 2))⁻¹) ^ 2 := by
    rw [inv_pow, ← Real.inv_one_add_tan_sq hc.ne', inv_inv]
  rw [e, Real.sqrt_sq (inv_nonneg.2 hc.le)]
  field_simp

theorem contDiffAt_arsinhTanHalf (l s : ℝ) (hc : Real.cos (l * s / 2) ≠ 0) : ContDiffAt ℝ ∞ (BubblingData.arsinhTanHalf l) s := by
  show ContDiffAt ℝ ∞ (fun t => Real.arsinh (Real.tan (l * t / 2))) s
  have h1 : ContDiffAt ℝ ∞ (fun t : ℝ => l * t / 2) s := by fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun t => Real.tan (l * t / 2)) s :=
    (Real.contDiffAt_tan.2 hc).comp s (f := fun t => l * t / 2) h1
  exact Real.contDiff_arsinh.contDiffAt.comp s (f := fun t => Real.tan (l * t / 2)) h2

theorem stripCoord_comp_chartMap_isSmoothNear_and_fderiv_le (I : ScaledChart) (CB : ℝ) (hr : 0 < I.scale) (hr1 : I.scale ≤ 1) (hrC : I.scale * Real.exp CB ≤ 1 / 10 ^ 6)
    (hch : AdaptedChart I.bubblingData.constants I.bubblingData.gluing I.bubblingData.baseData CB I.initialParameter I.parameterWindow (realFourSpaceToComplexPair I.center).2 I.slope I.complexChart I.complexCoordinate I.phaseMap I.heightFunction I.depthFunction I.localKappa)
    (hmem : I.initialParameter ∈ I.parameterWindow) (D : ℝ × ℝ → ℂ) (hD : BaseGeometry I.bubblingData.constants I.bubblingData.gluing D I.bubblingData.baseData CB) (hd : I.bubblingData.baseData.deformationTime ≤ I.initialParameter)
    (x : RealFourSpace) (hx : x ∈ ball (0 : RealFourSpace) 1) (j k : ℤ)
    (hs : |((I.bubblingData.baseData.baseData I.initialParameter).coord ((realFourSpaceToComplexPair (I.chartMap x)).2 + I.bubblingData.gluing.torusLattice j k)).re| < π / I.bubblingData.baseData.periodScale I.initialParameter - I.bubblingData.baseData.stripMargin) :
    IsSmoothNear (I.bubblingData.stripCoord I.initialParameter j k ∘ I.chartMap) x ∧ ‖fderiv ℝ (I.bubblingData.stripCoord I.initialParameter j k ∘ I.chartMap) x‖ ≤ 1 / 10 ^ 6 := by
  let li : RealFourSpace →L[ℝ] ℂ := I.scale • secondComplexCoord
  have hli : ∀ ξ, li ξ = (I.scale : ℂ) * (realFourSpaceToComplexPair ξ).2 := fun ξ => by
    simp [li, secondComplexCoord_apply, Complex.real_smul]
  have hlin : ∀ v, ‖li v‖ ≤ I.scale * ‖v‖ := fun v => by
    rw [hli, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (ChartMultiplicity.norm_realFourSpaceToComplexPair_snd_le v) hr.le
  have hη₀b : li x ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    have := mem_ball_zero_iff.1 hx
    calc ‖li x‖ ≤ I.scale * ‖x‖ := hlin x
      _ < 1 := by nlinarith [norm_nonneg x]
  have hF : ∀ ξ, (I.bubblingData.stripCoord I.initialParameter j k ∘ I.chartMap) ξ =
      BubblingData.arsinhTanHalf (I.bubblingData.baseData.periodScale I.initialParameter) ((I.bubblingData.baseData.baseData I.initialParameter).coord (I.complexChart (li ξ) + I.bubblingData.gluing.torusLattice j k)).re := by
    intro ξ; simp only [Function.comp, BubblingData.stripCoord, ChartMultiplicity.realFourSpaceToComplexPair_chartMap, hli]
  rw [ChartMultiplicity.realFourSpaceToComplexPair_chartMap] at hs
  simp only [← hli] at hs
  obtain ⟨G, h, hGa, hG0, -, -, hev⟩ := hch.carriesHolomorphicallyAt I.initialParameter hmem (li x) hη₀b
  have hid := hch.coord_base_eq (li x) hη₀b
  simp only [hid] at hGa hG0
  dsimp only at hev
  have E1 : ∀ᶠ y in 𝓝 (li x), (I.bubblingData.baseData.baseData I.initialParameter).coord (I.complexChart y + I.bubblingData.gluing.torusLattice j k) = G y + I.bubblingData.baseData.periods I.initialParameter j k ∧
      AnalyticAt ℂ G y := by
    filter_upwards [hev, isOpen_ball.mem_nhds hη₀b, hGa.eventually_analyticAt] with y hy hyb hyA
    refine ⟨?_, hyA⟩
    obtain ⟨-, hdz, -⟩ := hD.lattice_translate_coord_add I.initialParameter j k (I.complexChart y) (hch.mapsTo_ball hyb)
    rw [hdz, hy.1, hch.coord_base_eq y hyb]
  have E1' : ∀ᶠ ξ in 𝓝 x, (I.bubblingData.baseData.baseData I.initialParameter).coord (I.complexChart (li ξ) + I.bubblingData.gluing.torusLattice j k) = G (li ξ) + I.bubblingData.baseData.periods I.initialParameter j k ∧
      AnalyticAt ℂ G (li ξ) := (li.continuous.tendsto x).eventually E1
  have hℓ := hD.length_bounds_and_period I.initialParameter hd
  have hl : 0 < I.bubblingData.baseData.periodScale I.initialParameter := hℓ.1
  have hmg : 1 ≤ I.bubblingData.baseData.stripMargin := hD.threshold_margin_bounds.2.2.1
  have E1x := E1.self_of_nhds
  have hs' : |(G (li x) + I.bubblingData.baseData.periods I.initialParameter j k).re| < π / I.bubblingData.baseData.periodScale I.initialParameter - I.bubblingData.baseData.stripMargin := by rw [← E1x.1]; exact hs
  have hcos0 : 0 < Real.cos (I.bubblingData.baseData.periodScale I.initialParameter * (G (li x) + I.bubblingData.baseData.periods I.initialParameter j k).re / 2) := by
    apply Real.cos_pos_of_mem_Ioo
    have hpl : I.bubblingData.baseData.periodScale I.initialParameter * (π / I.bubblingData.baseData.periodScale I.initialParameter) = π := by field_simp
    have h1 : I.bubblingData.baseData.periodScale I.initialParameter * |(G (li x) + I.bubblingData.baseData.periods I.initialParameter j k).re| < π - I.bubblingData.baseData.periodScale I.initialParameter * I.bubblingData.baseData.stripMargin := by
      nlinarith [mul_lt_mul_of_pos_left hs' hl]
    have h2 : |I.bubblingData.baseData.periodScale I.initialParameter * (G (li x) + I.bubblingData.baseData.periods I.initialParameter j k).re| < π := by
      rw [abs_mul, abs_of_pos hl]; nlinarith
    have h3 := abs_lt.1 h2
    constructor <;> linarith [h3.1, h3.2]
  have hc1 : ContinuousAt (fun ξ => G (li ξ)) x := hGa.continuousAt.comp li.continuous.continuousAt
  have hc2 : ContinuousAt (fun ξ => Real.cos (I.bubblingData.baseData.periodScale I.initialParameter * (G (li ξ) + I.bubblingData.baseData.periods I.initialParameter j k).re / 2)) x := by
    fun_prop
  have E2 := hc2.eventually_ne hcos0.ne'
  refine ⟨?_, ?_⟩
  · filter_upwards [E1'.eventually_nhds, E1', E2] with ξ hξ1 hξ2 hξ3
    have hGs : ContDiffAt ℝ ∞ G (li ξ) := hξ2.2.contDiffAt.restrict_scalars ℝ
    have hin : ContDiffAt ℝ ∞ (fun ζ => (G (li ζ) + I.bubblingData.baseData.periods I.initialParameter j k).re) ξ :=
      Complex.reCLM.contDiff.contDiffAt.comp ξ (f := fun ζ => G (li ζ) + I.bubblingData.baseData.periods I.initialParameter j k)
        ((hGs.comp ξ (f := li) li.contDiff.contDiffAt).add contDiffAt_const)
    have hgs := (contDiffAt_arsinhTanHalf _ _ hξ3).comp ξ hin
    refine hgs.congr_of_eventuallyEq ?_
    filter_upwards [hξ1] with ζ hζ
    rw [hF, hζ.1]; rfl
  · have hfd : fderiv ℝ (I.bubblingData.stripCoord I.initialParameter j k ∘ I.chartMap) x =
        fderiv ℝ (fun ξ => BubblingData.arsinhTanHalf (I.bubblingData.baseData.periodScale I.initialParameter) (G (li ξ) + I.bubblingData.baseData.periods I.initialParameter j k).re) x := by
      apply Filter.EventuallyEq.fderiv_eq
      filter_upwards [E1'] with ζ hζ
      rw [hF, hζ.1]
    have hG' : HasFDerivAt G (((1 : ℂ →L[ℂ] ℂ).smulRight (deriv G (li x))).restrictScalars ℝ) (li x) :=
      hGa.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hin : HasFDerivAt (fun ξ => (G (li ξ) + I.bubblingData.baseData.periods I.initialParameter j k).re)
        (Complex.reCLM.comp ((((1 : ℂ →L[ℂ] ℂ).smulRight (deriv G (li x))).restrictScalars ℝ).comp li)) x :=
      Complex.reCLM.hasFDerivAt.comp x ((hG'.comp x li.hasFDerivAt).add_const _)
    have hall := (hasDerivAt_arsinhTanHalf _ _ hcos0).comp_hasFDerivAt x hin
    have hall' : HasFDerivAt (fun ξ => BubblingData.arsinhTanHalf (I.bubblingData.baseData.periodScale I.initialParameter) (G (li ξ) + I.bubblingData.baseData.periods I.initialParameter j k).re) _ x := hall
    rw [hfd, hall'.fderiv]
    have hq0 : 0 < (I.bubblingData.baseData.periodScale I.initialParameter / 2 / Real.cos (I.bubblingData.baseData.periodScale I.initialParameter * (G (li x) + I.bubblingData.baseData.periods I.initialParameter j k).re / 2)) := div_pos (div_pos hl two_pos) hcos0
    have hG0' : 0 < ‖deriv G (li x)‖ := norm_pos_iff.2 hG0
    have hbd : ‖(I.bubblingData.baseData.periodScale I.initialParameter / 2 / Real.cos (I.bubblingData.baseData.periodScale I.initialParameter * (G (li x) + I.bubblingData.baseData.periods I.initialParameter j k).re / 2)) • (Complex.reCLM.comp ((((1 : ℂ →L[ℂ] ℂ).smulRight (deriv G (li x))).restrictScalars ℝ).comp li))‖
        ≤ (I.bubblingData.baseData.periodScale I.initialParameter / 2 / Real.cos (I.bubblingData.baseData.periodScale I.initialParameter * (G (li x) + I.bubblingData.baseData.periods I.initialParameter j k).re / 2)) * (‖deriv G (li x)‖ * I.scale) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq0]
      refine mul_le_mul_of_nonneg_left ?_ hq0.le
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, Complex.reCLM_apply, smul_eq_mul,
        Real.norm_eq_abs]
      calc |(li v * deriv G (li x)).re| ≤ ‖li v * deriv G (li x)‖ := Complex.abs_re_le_norm _
        _ = ‖li v‖ * ‖deriv G (li x)‖ := norm_mul _ _
        _ ≤ I.scale * ‖v‖ * ‖deriv G (li x)‖ := by gcongr; exact hlin v
        _ = _ := by ring
    have hU := (hev.self_of_nhds).2.1
    rw [hid] at hU
    obtain ⟨hzb, -, hdu, -⟩ := hD.lattice_translate_coord_add I.initialParameter j k (I.complexChart (li x)) (hch.mapsTo_ball hη₀b)
    have hstr := ((hD.coord_surjOn_strip I.initialParameter hd).2 _ hzb (by rw [E1x.1]; exact hs'.le)).2
    rw [hdu, E1x.1] at hstr
    have hkey : (I.bubblingData.baseData.periodScale I.initialParameter / 2 / Real.cos (I.bubblingData.baseData.periodScale I.initialParameter * (G (li x) + I.bubblingData.baseData.periods I.initialParameter j k).re / 2)) * ‖deriv G (li x)‖ = Real.exp ((I.heightFunction (I.initialParameter, li x) - I.bubblingData.baseData.offsetCoeff I.initialParameter) / 2) := by
      rw [← Real.exp_log (mul_pos hq0 hG0'), Real.log_mul hq0.ne' hG0'.ne']
      congr 1
      simp only [logNorm] at hU
      linarith
    have hUh : |I.heightFunction (I.initialParameter, li x)| ≤ CB := by
      have := (hch.jetBound.2.2.1 (I.initialParameter, li x) (Set.mk_mem_prod hmem hη₀b)).2 0 (by norm_num)
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    have hco := hℓ.2.2.1
    have hexp : Real.exp ((I.heightFunction (I.initialParameter, li x) - I.bubblingData.baseData.offsetCoeff I.initialParameter) / 2) ≤ Real.exp CB :=
      Real.exp_le_exp.2 (by linarith [(abs_le.1 hUh).2, (abs_le.1 hco).1])
    calc _ ≤ (I.bubblingData.baseData.periodScale I.initialParameter / 2 / Real.cos (I.bubblingData.baseData.periodScale I.initialParameter * (G (li x) + I.bubblingData.baseData.periods I.initialParameter j k).re / 2)) * (‖deriv G (li x)‖ * I.scale) := hbd
      _ = I.scale * ((I.bubblingData.baseData.periodScale I.initialParameter / 2 / Real.cos (I.bubblingData.baseData.periodScale I.initialParameter * (G (li x) + I.bubblingData.baseData.periods I.initialParameter j k).re / 2)) * ‖deriv G (li x)‖) := by ring
      _ ≤ I.scale * Real.exp CB := by rw [hkey]; exact mul_le_mul_of_nonneg_left hexp hr.le
      _ ≤ 1 / 10 ^ 6 := hrC

end ChartMultiplicity
end MonopoleEquations.BubbleGluing
