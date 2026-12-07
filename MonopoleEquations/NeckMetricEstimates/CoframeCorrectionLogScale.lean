import MonopoleEquations.NeckMetricEstimates.WidthShiftedCoframeCorrection
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledCoframeBounds
open HolomorphicMapRealForm BubbleGluing

variable {I : ScaledChart} {CB r : ℝ}

theorem widthCutoff_chartMap_eq_zero_of_large_width (h : ChartHypotheses I CB r) (hz : ScaledCoframeHypotheses I) (hM : 10 * I.centerHeight < I.bubblingData.widthAt I.exponent I.center) {ξ : RealFourSpace}
    (hξ : ξ ∈ ball (0 : RealFourSpace) 1) : I.bubblingData.widthCutoff I.exponent (I.chartMap ξ) = 0 := by
  have hx := hz.mapsTo_chartMap_gluingRegion hξ
  have hL := gluing_depth_pos hz.numericalHypotheses
  have hah : 0 < BubblingData.height (I.chartMap ξ) := lt_trans (Real.rpow_pos_of_pos hL _) hx.2.1
  have ha0 := centerHeight_pos h
  have hM0 : 0 < I.bubblingData.widthAt I.exponent I.center := widthOfDepth_pos hz.numericalHypotheses _ _
  have hMx : 0 < I.bubblingData.widthAt I.exponent (I.chartMap ξ) := widthOfDepth_pos hz.numericalHypotheses _ _
  have l0 : Real.log (BubblingData.height (I.chartMap ξ)) - Real.log I.centerHeight ≤ 1 / 10 ^ 6 := (abs_le.1 (hz.abs_logScales_sub_le 0 ξ hξ)).2
  have l3 : -(1 / 10 ^ 6) ≤ Real.log (I.bubblingData.widthAt I.exponent (I.chartMap ξ)) - Real.log (I.bubblingData.widthAt I.exponent I.center) :=
    (abs_le.1 (hz.abs_logScales_sub_le 3 ξ hξ)).1
  have e1 : BubblingData.height (I.chartMap ξ) ≤ I.centerHeight * (11 / 10) := by
    have h1 : BubblingData.height (I.chartMap ξ) ≤ Real.exp (Real.log I.centerHeight + 1 / 10 ^ 6) :=
      (Real.log_le_iff_le_exp hah).1 (by linarith)
    rw [Real.exp_add, Real.exp_log ha0] at h1
    have hb : Real.exp (1 / 10 ^ 6) ≤ 11 / 10 := by
      have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 1 / 10 ^ 6) (by norm_num))).2
      nlinarith
    nlinarith
  have e3 : I.bubblingData.widthAt I.exponent I.center * (9 / 10) ≤ I.bubblingData.widthAt I.exponent (I.chartMap ξ) := by
    have h1 : Real.exp (Real.log (I.bubblingData.widthAt I.exponent I.center) + -(1 / 10 ^ 6)) ≤ I.bubblingData.widthAt I.exponent (I.chartMap ξ) := by
      rw [← Real.exp_log hMx]; exact Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_add, Real.exp_log hM0] at h1
    have hb : 9 / 10 ≤ Real.exp (-(1 / 10 ^ 6)) := by
      have := Real.add_one_le_exp (-(1 / 10 ^ 6 : ℝ)); linarith
    nlinarith
  have hRg : I.bubblingData.IsAdmissibleHeightDepth I.exponent (BubblingData.height (I.chartMap ξ)) (I.bubblingData.baseDepth (I.chartMap ξ)) := by
    have := (hz.pt_baseChartData_localChart ξ hξ).2.2.2
    rw [height_chartMap, baseDepth_chartMap, ← snd_realFourSpaceToComplexPair_localChart]; exact this
  have hML : I.bubblingData.fullWidth ≤ I.bubblingData.widthAt I.exponent (I.chartMap ξ) := (hz.profileBounds.1 I.bubblingData hz.numericalHypotheses I.exponent _ _ hRg).2.2.1
  have hbe : I.bubblingData.baseDepth (I.chartMap ξ) ≤ I.bubblingData.gluing.depth / 2 := hz.depth_le_half_gluingDepth _ hx.1
  have hA := hz.numericalHypotheses.1
  unfold BubblingData.widthCutoff BubblingData.shiftedHeight
  apply Real.smoothTransition.zero_of_nonpos
  have : (BubblingData.height (I.chartMap ξ) + I.bubblingData.baseDepth (I.chartMap ξ) / 2) / I.bubblingData.widthAt I.exponent (I.chartMap ξ) ≤ 2 / 5 := by
    rw [div_le_iff₀ hMx]; unfold BubblingData.fullWidth at hML; linarith
  linarith

theorem coframeCorrectionTerm_eq_zero_of_large_width (h : ChartHypotheses I CB r) (hz : ScaledCoframeHypotheses I) (hM : 10 * I.centerHeight < I.bubblingData.widthAt I.exponent I.center) {ξ : RealFourSpace}
    (hξ : ξ ∈ ball (0 : RealFourSpace) 1) : coframeCorrectionTerm I ξ = 0 := by
  rw [coframeCorrectionTerm_eq, widthCutoff_baseChartData_localChart, widthCutoff_chartMap_eq_zero_of_large_width h hz hM hξ]; simp

def logScaleIncrement (I : ScaledChart) (ξ : RealFourSpace) : ℝ := I.bubblingData.logScales I.exponent 3 (I.chartMap ξ) - I.bubblingData.logScales I.exponent 3 I.center
def weightedLogScaleFDeriv (I : ScaledChart) (ξ : RealFourSpace) : RealFourSpace →L[ℝ] ℝ := (I.bubblingData.widthAt I.exponent I.center / (I.scale * I.centerHeight)) •
  ((I.bubblingData.widthCutoff I.exponent (I.chartMap ξ) * Real.exp (logScaleIncrement I ξ)) • fderiv ℝ (fun y => I.bubblingData.logScales I.exponent 3 (I.chartMap y)) ξ)

theorem coframeCorrectionTerm_eq_weightedLogScaleFDeriv (h : ChartHypotheses I CB r) (hz : ScaledCoframeHypotheses I) {ξ : RealFourSpace} (hξ : ξ ∈ ball (0 : RealFourSpace) 1) : coframeCorrectionTerm I ξ = covectorFirstComplexComponentCLM (weightedLogScaleFDeriv I ξ) := by
  rw [coframeCorrectionTerm_eq, widthCutoff_baseChartData_localChart, fderiv_widthAt_comp_fderiv_localChart h hz hξ, weightedLogScaleFDeriv, logScaleIncrement]
  congr 1
  simp only [smul_smul]
  congr 1
  ring

theorem fderiv_logScaleIncrement (I : ScaledChart) : fderiv ℝ (logScaleIncrement I) = fderiv ℝ (fun y => I.bubblingData.logScales I.exponent 3 (I.chartMap y)) := by
  funext ξ; exact fderiv_sub_const _

end ScaledCoframeBounds
end MonopoleEquations
