import MonopoleEquations.NeckMetricEstimates.ScaledChartComparisonForm
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledChartComparisonBounds
open HolomorphicMapRealForm BubbleGluing

namespace ScaledCuspChart
variable (J : ScaledChart)

def baseChartDepth (y : RealFourSpace) : ℝ := J.bubblingData.baseData.depth (J.complexChart (realFourSpaceToComplexPair y).2)

theorem baseDepth_baseMapLift (y : RealFourSpace) : J.bubblingData.baseDepth (BubblingData.baseMapLift J.complexChart y) = baseChartDepth J y := by
  show J.bubblingData.baseData.depth (realFourSpaceToComplexPair (BubblingData.baseMapLift J.complexChart y)).2 = _
  rw [realFourSpaceToComplexPair_baseMapLift]; rfl

theorem widthAt_baseMapLift (p : ℝ) (y : RealFourSpace) : J.bubblingData.widthAt p (BubblingData.baseMapLift J.complexChart y) = J.bubblingData.widthOfDepth p (baseChartDepth J y) := by
  show J.bubblingData.widthOfDepth p (J.bubblingData.baseDepth (BubblingData.baseMapLift J.complexChart y)) = _
  rw [baseDepth_baseMapLift]

def fderivLogScales (a : Fin 4) (ξ : RealFourSpace) : RealFourSpace →L[ℝ] ℝ := fderiv ℝ (J.bubblingData.logScales J.exponent a ∘ J.chartMap) ξ

def normalCovectorDivWidth (ξ : RealFourSpace) : RealFourSpace →L[ℝ] ℝ := J.bubblingData.widthCutoff J.exponent (J.chartMap ξ) • fderivLogScales J 3 ξ -
  (BubblingData.height (J.chartMap ξ) / J.bubblingData.widthAt J.exponent (J.chartMap ξ)) • fderivLogScales J 0 ξ -
  ((J.bubblingData.constants.lengthOffset + J.bubblingData.baseDepth (J.chartMap ξ)) / (2 * J.bubblingData.widthAt J.exponent (J.chartMap ξ))) • fderivLogScales J 1 ξ

theorem logScales_zero_comp_chartMap : J.bubblingData.logScales J.exponent 0 ∘ J.chartMap = fun ξ => Real.log (BubblingData.height (J.localChart ξ)) := by
  funext y; simp [BubblingData.logScales, ScaledChart.chartMap, height_baseMapLift]
theorem logScales_one_comp_chartMap : J.bubblingData.logScales J.exponent 1 ∘ J.chartMap = fun ξ => Real.log (J.bubblingData.constants.lengthOffset + baseChartDepth J (J.localChart ξ)) := by
  funext y; simp [BubblingData.logScales, ScaledChart.chartMap, baseDepth_baseMapLift]
theorem logScales_three_comp_chartMap : J.bubblingData.logScales J.exponent 3 ∘ J.chartMap = fun ξ => Real.log (J.bubblingData.widthOfDepth J.exponent (baseChartDepth J (J.localChart ξ))) := by
  funext y; simp [BubblingData.logScales, ScaledChart.chartMap, widthAt_baseMapLift]

theorem fderiv_comp_localChart_eq_mul_fderiv_log {f : RealFourSpace → ℝ} {ξ : RealFourSpace} (hd : DifferentiableAt ℝ J.localChart ξ) (hf : DifferentiableAt ℝ f (J.localChart ξ))
    (hpos : 0 < f (J.localChart ξ)) (v : RealFourSpace) :
    fderiv ℝ f (J.localChart ξ) (fderiv ℝ J.localChart ξ v) = f (J.localChart ξ) * fderiv ℝ (fun ξ => Real.log (f (J.localChart ξ))) ξ v := by
  have h1 : HasFDerivAt (fun ξ => f (J.localChart ξ)) ((fderiv ℝ f (J.localChart ξ)).comp (fderiv ℝ J.localChart ξ)) ξ :=
    hf.hasFDerivAt.comp ξ hd.hasFDerivAt
  rw [(h1.log hpos.ne').fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  field_simp

theorem widthOfDepth_pos (hN : J.bubblingData.NumericalHypotheses) (p b : ℝ) : 0 < J.bubblingData.widthOfDepth p b := by
  have hL : 0 < J.bubblingData.gluing.depth := by
    by_contra h
    have h0 : √J.bubblingData.gluing.depth = 0 := Real.sqrt_eq_zero'.2 (le_of_not_gt h)
    have := hN.2.2.2.2; rw [h0, mul_zero] at this; norm_num at this
  have hA := hN.1
  unfold BubblingData.widthOfDepth BubblingData.fullWidth; positivity

theorem normalCovectorDivWidth_eq_and_fderivLogScales_one_eq (hN : J.bubblingData.NumericalHypotheses) (hP : ProfileJetBounds) {ξ : RealFourSpace} (σ : ℝ) (hd : DifferentiableAt ℝ J.localChart ξ)
    (hPt : (J.baseChartData σ).IsRegularPoint J.exponent 0 (J.localChart ξ)) :
    ((J.baseChartData σ).widthAt J.exponent (J.localChart ξ))⁻¹ • (((J.baseChartData σ).widthCutoff J.exponent (J.localChart ξ) • fderiv ℝ ((J.baseChartData σ).widthAt J.exponent) (J.localChart ξ) -
      fderiv ℝ (J.baseChartData σ).shiftedHeight (J.localChart ξ)) ∘L fderiv ℝ J.localChart ξ) = normalCovectorDivWidth J ξ ∧
    (J.bubblingData.constants.lengthOffset + (J.baseChartData σ).baseDepth (J.localChart ξ))⁻¹ • (fderiv ℝ ((J.baseChartData σ).baseDepth) (J.localChart ξ) ∘L fderiv ℝ J.localChart ξ) =
      fderivLogScales J 1 ξ := by
  set x := J.localChart ξ with hx
  obtain ⟨-, hsb, -, hRg⟩ := hPt
  have hbK : (J.baseChartData σ).baseDepth = baseChartDepth J := rfl
  have hMK : (J.baseChartData σ).widthAt J.exponent = fun y => J.bubblingData.widthOfDepth J.exponent (baseChartDepth J y) := rfl
  have hXK : (J.baseChartData σ).shiftedHeight = fun y => BubblingData.height y + baseChartDepth J y / 2 := rfl
  have hbd : DifferentiableAt ℝ (baseChartDepth J) x := by
    have e : baseChartDepth J = (J.bubblingData.baseData.depth ∘ J.complexChart) ∘ secondComplexCoord := by funext y; simp [baseChartDepth, secondComplexCoord_apply]
    have h := hsb.self_of_nhds.differentiableAt (by simp)
    rw [← secondComplexCoord_apply] at h
    rw [e]; exact (show DifferentiableAt ℝ (J.bubblingData.baseData.depth ∘ J.complexChart) (secondComplexCoord x) from h).comp x secondComplexCoord.differentiableAt
  have hwd : DifferentiableAt ℝ (fun y => J.bubblingData.widthOfDepth J.exponent (baseChartDepth J y)) x := by
    have h1 := ((hP.1 J.bubblingData hN J.exponent (BubblingData.height x) (baseChartDepth J x) hRg).2.1).self_of_nhds.differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun b : ℝ => (J.exponent, b)) (baseChartDepth J x) := by fun_prop
    exact (h1.comp (baseChartDepth J x) h2).comp x hbd
  have hahd : DifferentiableAt ℝ BubblingData.height x := by rw [height_eq_neg_piLpProj]; exact (-(piLpProj ℝ (0 : Fin 4))).differentiableAt
  have hah : 1 < BubblingData.height x := hRg.1
  have hb0 : 0 ≤ baseChartDepth J x := hRg.2.1
  have hA : 1 ≤ J.bubblingData.constants.lengthOffset := hN.1
  have hMp := widthOfDepth_pos J hN J.exponent (baseChartDepth J x)
  have e0 := fderiv_comp_localChart_eq_mul_fderiv_log J hd hahd (by linarith)
  have e1 := fderiv_comp_localChart_eq_mul_fderiv_log J hd (f := fun y => J.bubblingData.constants.lengthOffset + baseChartDepth J y) ((differentiableAt_const _).add hbd) (by show 0 < J.bubblingData.constants.lengthOffset + baseChartDepth J x; linarith)
  have e3 := fderiv_comp_localChart_eq_mul_fderiv_log J hd hwd hMp
  rw [← logScales_zero_comp_chartMap] at e0; rw [← logScales_one_comp_chartMap] at e1; rw [← logScales_three_comp_chartMap] at e3
  rw [← hx] at e0 e1 e3
  have hf1 : fderiv ℝ (fun y => J.bubblingData.constants.lengthOffset + baseChartDepth J y) x = fderiv ℝ (baseChartDepth J) x := fderiv_const_add _
  rw [hf1] at e1
  have eX : fderiv ℝ (fun y => BubblingData.height y + baseChartDepth J y / 2) x = fderiv ℝ BubblingData.height x + (1 / 2 : ℝ) • fderiv ℝ (baseChartDepth J) x := by
    rw [show (fun y => BubblingData.height y + baseChartDepth J y / 2) = fun y => BubblingData.height y + (1 / 2 : ℝ) * baseChartDepth J y by funext y; ring]
    exact (hahd.hasFDerivAt.add (hbd.hasFDerivAt.const_mul (1 / 2 : ℝ))).fderiv
  have hax : BubblingData.height (J.chartMap ξ) = BubblingData.height x := height_baseMapLift _ _
  have hbx : J.bubblingData.baseDepth (J.chartMap ξ) = baseChartDepth J x := baseDepth_baseMapLift _ _
  have hMx : J.bubblingData.widthAt J.exponent (J.chartMap ξ) = J.bubblingData.widthOfDepth J.exponent (baseChartDepth J x) := widthAt_baseMapLift _ _ _
  have hmu : J.bubblingData.widthCutoff J.exponent (J.chartMap ξ) = (J.baseChartData σ).widthCutoff J.exponent x := (baseChartData_widthCutoff J σ J.exponent x).symm
  constructor
  · rw [hMK, hXK, eX]
    ext v
    simp only [normalCovectorDivWidth, fderivLogScales, hax, hbx, hMx, hmu, smul_apply, ContinuousLinearMap.comp_apply, sub_apply, add_apply,
      smul_eq_mul, e0, e1, e3]
    field_simp
    ring
  · rw [hbK]
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul, fderivLogScales, e1]
    have : 0 < J.bubblingData.constants.lengthOffset + baseChartDepth J x := by linarith
    field_simp

end ScaledCuspChart
end ScaledChartComparisonBounds
end MonopoleEquations
