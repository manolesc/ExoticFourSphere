import MonopoleEquations.NeckMetricEstimates.ScaledPotentialAndCoframeLowerBound
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledCoframeBounds
open HolomorphicMapRealForm BubbleGluing

def covectorFirstComplexComponentCLM : (RealFourSpace →L[ℝ] ℝ) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) := ContinuousLinearMap.compL ℝ RealFourSpace ℝ RealFourSpace (complexInlCLM ∘L Complex.ofRealCLM)
theorem covectorFirstComplexComponentCLM_apply (l : RealFourSpace →L[ℝ] ℝ) (v : RealFourSpace) : covectorFirstComplexComponentCLM l v = complexInlCLM (l v : ℂ) := rfl

def coframeCorrectionTerm (I : ScaledChart) (ξ : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace := I.scalingInv ∘L
  ofComplexCoords (Complex.ofRealCLM ∘L ((I.baseChartData I.initialParameter).widthCutoff I.exponent (I.localChart ξ) • fderiv ℝ ((I.baseChartData I.initialParameter).widthAt I.exponent) (I.localChart ξ))) 0 ∘L
  fderiv ℝ I.localChart ξ

variable {I : ScaledChart} {CB r : ℝ}

theorem scaledWidthShiftedCoframe_eq (z : ℝ × RealFourSpace) : I.scaledWidthShiftedCoframe z = I.scaledCoframe z + coframeCorrectionTerm I z.2 := by
  simp only [ScaledChart.scaledWidthShiftedCoframe, ScaledChart.scaledCoframe, BubblingData.widthShiftedCoframe, coframeCorrectionTerm]
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]; rfl

theorem coframeCorrectionTerm_eq (ξ : RealFourSpace) : coframeCorrectionTerm I ξ = covectorFirstComplexComponentCLM ((I.scale * I.centerHeight)⁻¹ • ((I.baseChartData I.initialParameter).widthCutoff I.exponent (I.localChart ξ) •
    (fderiv ℝ ((I.baseChartData I.initialParameter).widthAt I.exponent) (I.localChart ξ) ∘L fderiv ℝ I.localChart ξ))) := by
  refine clm_ext_complexCoords (fun v => ?_) (fun v => ?_)
  · simp only [coframeCorrectionTerm, ScaledChart.scalingInv]
    change firstComplexCoord (diagonalCLM _ _ _) = _
    simp [firstComplexCoord_diagonalCLM, firstComplexCoord_ofComplexCoords, covectorFirstComplexComponentCLM_apply, firstComplexCoord_complexInlCLM]
  · simp only [coframeCorrectionTerm, ScaledChart.scalingInv]
    change secondComplexCoord (diagonalCLM _ _ _) = _
    simp [secondComplexCoord_diagonalCLM, secondComplexCoord_ofComplexCoords, covectorFirstComplexComponentCLM_apply, secondComplexCoord_complexInlCLM]

theorem widthAt_baseChartData_localChart (ξ : RealFourSpace) : (I.baseChartData I.initialParameter).widthAt I.exponent (I.localChart ξ) = I.bubblingData.widthAt I.exponent (I.chartMap ξ) := by
  show I.bubblingData.widthOfDepth I.exponent (I.bubblingData.baseData.depth (I.complexChart (realFourSpaceToComplexPair (I.localChart ξ)).2)) = I.bubblingData.widthOfDepth I.exponent (I.bubblingData.baseDepth (I.chartMap ξ))
  rw [baseDepth_chartMap, snd_realFourSpaceToComplexPair_localChart]

theorem widthCutoff_baseChartData_localChart (ξ : RealFourSpace) : (I.baseChartData I.initialParameter).widthCutoff I.exponent (I.localChart ξ) = I.bubblingData.widthCutoff I.exponent (I.chartMap ξ) := by
  show smoothStep (5 * ((BubblingData.height (I.localChart ξ) + I.bubblingData.baseData.depth (I.complexChart (realFourSpaceToComplexPair (I.localChart ξ)).2) / 2) / (I.baseChartData I.initialParameter).widthAt I.exponent (I.localChart ξ)) - 2) =
    smoothStep (5 * ((BubblingData.height (I.chartMap ξ) + I.bubblingData.baseDepth (I.chartMap ξ) / 2) / I.bubblingData.widthAt I.exponent (I.chartMap ξ)) - 2)
  rw [widthAt_baseChartData_localChart, baseDepth_chartMap, snd_realFourSpaceToComplexPair_localChart, height_chartMap]

theorem logScales_three_eq_log_widthAt (x : RealFourSpace) : I.bubblingData.logScales I.exponent 3 x = Real.log (I.bubblingData.widthAt I.exponent x) := rfl

theorem widthOfDepth_pos (hN : I.bubblingData.NumericalHypotheses) (p b : ℝ) : 0 < I.bubblingData.widthOfDepth p b := by
  have hL : 0 < I.bubblingData.gluing.depth := by
    by_contra h
    have : √I.bubblingData.gluing.depth = 0 := Real.sqrt_eq_zero'.2 (not_lt.1 h)
    have := hN.2.2.2.2; rw [‹√I.bubblingData.gluing.depth = 0›, mul_zero] at this; norm_num at this
  have : 0 < I.bubblingData.fullWidth := by unfold BubblingData.fullWidth; linarith [hN.1]
  unfold BubblingData.widthOfDepth; positivity

theorem gluing_depth_pos (hN : I.bubblingData.NumericalHypotheses) : 0 < I.bubblingData.gluing.depth := by
  by_contra h
  have h0 : √I.bubblingData.gluing.depth = 0 := Real.sqrt_eq_zero'.2 (not_lt.1 h)
  have := hN.2.2.2.2; rw [h0, mul_zero] at this; norm_num at this

structure ScaledCoframeHypotheses (I : ScaledChart) : Prop where
  numericalHypotheses : I.bubblingData.NumericalHypotheses
  profileBounds : ProfileJetBounds
  pt_baseChartData_localChart : ∀ ξ ∈ ball (0 : RealFourSpace) 1, (I.baseChartData I.initialParameter).IsRegularPoint I.exponent 0 (I.localChart ξ)
  smoothAt_logScales_three_comp_chartMap : ∀ ξ ∈ ball (0 : RealFourSpace) 1, IsSmoothNear (I.bubblingData.logScales I.exponent 3 ∘ I.chartMap) ξ
  abs_logScales_sub_le : ∀ a, ∀ ξ ∈ ball (0 : RealFourSpace) 1, |I.bubblingData.logScales I.exponent a (I.chartMap ξ) - I.bubblingData.logScales I.exponent a I.center| ≤ 1 / 10 ^ 6
  mapsTo_chartMap_gluingRegion : MapsTo I.chartMap (ball 0 1) (I.bubblingData.gluingRegion I.exponent)
  depth_le_half_gluingDepth : ∀ z ∈ I.bubblingData.gluing.cuspComplement, I.bubblingData.baseData.depth z ≤ I.bubblingData.gluing.depth / 2

def widthAtChartPoint (I : ScaledChart) (t : ℂ) : ℝ := I.bubblingData.widthOfDepth I.exponent (I.bubblingData.baseData.depth (I.complexChart t))

theorem differentiableAt_widthAtChartPoint (hz : ScaledCoframeHypotheses I) {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) : DifferentiableAt ℝ (widthAtChartPoint I) (scaledSecondCoord I ξ) := by
  obtain ⟨_, hbe, _, hRg⟩ := hz.pt_baseChartData_localChart ξ hξ
  have hbe' : IsSmoothNear (fun t => I.bubblingData.baseData.depth (I.complexChart t)) (scaledSecondCoord I ξ) := by rw [← snd_realFourSpaceToComplexPair_localChart]; exact hbe
  have hRg' : I.bubblingData.IsAdmissibleHeightDepth I.exponent (BubblingData.height (I.localChart ξ)) (I.bubblingData.baseData.depth (I.complexChart (scaledSecondCoord I ξ))) := by rw [← snd_realFourSpaceToComplexPair_localChart]; exact hRg
  have hprof := (hz.profileBounds.1 I.bubblingData hz.numericalHypotheses I.exponent _ _ hRg').2.1
  have d1 : DifferentiableAt ℝ (fun b => I.bubblingData.widthOfDepth I.exponent b) (I.bubblingData.baseData.depth (I.complexChart (scaledSecondCoord I ξ))) :=
    (hprof.self_of_nhds.differentiableAt withTop_top_ne_zero).comp _ (hasFDerivAt_prodMk_right I.exponent _).differentiableAt
  exact d1.comp (f := fun t => I.bubblingData.baseData.depth (I.complexChart t)) (scaledSecondCoord I ξ) (hbe'.self_of_nhds.differentiableAt withTop_top_ne_zero)

theorem hasFDerivAt_baseChartData_widthAt (hz : ScaledCoframeHypotheses I) {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) :
    HasFDerivAt ((I.baseChartData I.initialParameter).widthAt I.exponent) (fderiv ℝ (widthAtChartPoint I) (scaledSecondCoord I ξ) ∘L secondComplexCoord) (I.localChart ξ) := by
  have e : (I.baseChartData I.initialParameter).widthAt I.exponent = fun x => widthAtChartPoint I (secondComplexCoord x) := by funext x; rw [secondComplexCoord_eq]; rfl
  rw [e]
  have hc : scaledSecondCoord I ξ = secondComplexCoord (I.localChart ξ) := by rw [secondComplexCoord_eq, snd_realFourSpaceToComplexPair_localChart]
  have hg : HasFDerivAt (widthAtChartPoint I) (fderiv ℝ (widthAtChartPoint I) (scaledSecondCoord I ξ)) (secondComplexCoord (I.localChart ξ)) := by
    rw [← hc]; exact (differentiableAt_widthAtChartPoint hz hξ).hasFDerivAt
  exact hg.comp (I.localChart ξ) secondComplexCoord.hasFDerivAt

theorem secondComplexCoord_fderiv_localChart_inl (h : ChartHypotheses I CB r) {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) (s : ℂ) :
    secondComplexCoord (fderiv ℝ I.localChart ξ (complexInlCLM s)) = 0 := by
  have hd := differentiableAt_shiftedPhase h (scaledSecondCoord_mem_ball h hξ) (h.adaptedChart.jetBound.2.1 _ (initialParameterPoint_mem (w := (I.initialParameter, ξ)) h hξ)).1
  rw [(hasFDerivAt_localChart I hd).fderiv, secondComplexCoord_ofComplexCoords]
  simp [secondComplexCoord_complexInlCLM]

theorem coframeCorrectionTerm_apply_inl (h : ChartHypotheses I CB r) (hz : ScaledCoframeHypotheses I) {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) (s : ℂ) : coframeCorrectionTerm I ξ (complexInlCLM s) = 0 := by
  rw [coframeCorrectionTerm_eq, covectorFirstComplexComponentCLM_apply, (hasFDerivAt_baseChartData_widthAt hz hξ).fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, secondComplexCoord_fderiv_localChart_inl h hξ s, map_zero,
    smul_zero, Complex.ofReal_zero]

theorem secondComplexCoord_coframeCorrectionTerm (ξ v : RealFourSpace) : secondComplexCoord (coframeCorrectionTerm I ξ v) = 0 := by rw [coframeCorrectionTerm_eq, covectorFirstComplexComponentCLM_apply, secondComplexCoord_complexInlCLM]

theorem fderiv_widthAt_comp_fderiv_localChart (h : ChartHypotheses I CB r) (hz : ScaledCoframeHypotheses I) {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) :
    fderiv ℝ ((I.baseChartData I.initialParameter).widthAt I.exponent) (I.localChart ξ) ∘L fderiv ℝ I.localChart ξ = I.bubblingData.widthAt I.exponent I.center •
      (Real.exp (I.bubblingData.logScales I.exponent 3 (I.chartMap ξ) - I.bubblingData.logScales I.exponent 3 I.center) • fderiv ℝ (fun y => I.bubblingData.logScales I.exponent 3 (I.chartMap y)) ξ) := by
  have hd := differentiableAt_shiftedPhase h (scaledSecondCoord_mem_ball h hξ) (h.adaptedChart.jetBound.2.1 _ (initialParameterPoint_mem (w := (I.initialParameter, ξ)) h hξ)).1
  have hc : HasFDerivAt (fun y => I.bubblingData.widthAt I.exponent (I.chartMap y))
      (fderiv ℝ ((I.baseChartData I.initialParameter).widthAt I.exponent) (I.localChart ξ) ∘L fderiv ℝ I.localChart ξ) ξ := by
    have := (hasFDerivAt_baseChartData_widthAt hz hξ).differentiableAt.hasFDerivAt.comp ξ (hasFDerivAt_localChart I hd)
    rw [← (hasFDerivAt_localChart I hd).fderiv] at this
    have e : (fun y => I.bubblingData.widthAt I.exponent (I.chartMap y)) = (I.baseChartData I.initialParameter).widthAt I.exponent ∘ I.localChart := by
      funext y; exact (widthAt_baseChartData_localChart y).symm
    rw [e]; exact this
  have hL : DifferentiableAt ℝ (fun y => I.bubblingData.logScales I.exponent 3 (I.chartMap y)) ξ :=
    (hz.smoothAt_logScales_three_comp_chartMap ξ hξ).self_of_nhds.differentiableAt withTop_top_ne_zero
  have he : HasFDerivAt (fun y => I.bubblingData.widthAt I.exponent (I.chartMap y)) (I.bubblingData.widthAt I.exponent I.center •
      (Real.exp (I.bubblingData.logScales I.exponent 3 (I.chartMap ξ) - I.bubblingData.logScales I.exponent 3 I.center) • fderiv ℝ (fun y => I.bubblingData.logScales I.exponent 3 (I.chartMap y)) ξ)) ξ := by
    have e : (fun y => I.bubblingData.widthAt I.exponent (I.chartMap y)) =
        fun y => I.bubblingData.widthAt I.exponent I.center * Real.exp (I.bubblingData.logScales I.exponent 3 (I.chartMap y) - I.bubblingData.logScales I.exponent 3 I.center) := by
      funext y
      have p1 : 0 < I.bubblingData.widthAt I.exponent (I.chartMap y) := widthOfDepth_pos hz.numericalHypotheses I.exponent (I.bubblingData.baseDepth (I.chartMap y))
      have p2 : 0 < I.bubblingData.widthAt I.exponent I.center := widthOfDepth_pos hz.numericalHypotheses I.exponent (I.bubblingData.baseDepth I.center)
      rw [logScales_three_eq_log_widthAt, logScales_three_eq_log_widthAt, Real.exp_sub, Real.exp_log p1, Real.exp_log p2]
      field_simp
    rw [e]
    exact ((hL.hasFDerivAt.sub_const _).exp).const_mul _
  exact hc.unique he

end ScaledCoframeBounds
end MonopoleEquations
