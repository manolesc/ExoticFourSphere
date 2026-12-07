import MonopoleEquations.NeckMetricEstimates.ScaledChartComplexCoordinates
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledChartComparisonBounds
open HolomorphicMapRealForm BubbleGluing

def UniformScaledChartBounds (κ A CB r : ℝ) : Prop := (∀ I : AdmissibleChart κ A CB r, I.1.chartMap 0 = I.1.center ∧ ContDiffOn ℝ ∞ I.1.localChart (ball 0 1) ∧
    ContDiffOn ℝ ∞ I.1.chartMap (ball 0 1) ∧ MapsTo I.1.chartMap (ball 0 1) (I.1.bubblingData.gluingRegion I.1.exponent) ∧ ∀ ξ ∈ ball (0 : RealFourSpace) 1,
      |BubblingData.height (I.1.chartMap ξ) / I.1.centerHeight - 1| ≤ 2 * r ∧ (fderiv ℝ I.1.localChart ξ).IsInvertible ∧ (realFourSpaceToComplexPair (I.1.localChart ξ)).2 ∈ ball (0 : ℂ) 1 ∧
      (∀ σ ∈ I.1.parameterWindow, (I.1.baseChartData σ).IsRegularPoint I.1.exponent 0 (I.1.localChart ξ)) ∧ (∀ a, IsSmoothNear (I.1.bubblingData.logScales I.1.exponent a ∘ I.1.chartMap) ξ ∧
        ‖fderiv ℝ (I.1.bubblingData.logScales I.1.exponent a ∘ I.1.chartMap) ξ‖ ≤ 1 / 10 ^ 6 ∧
        |I.1.bubblingData.logScales I.1.exponent a (I.1.chartMap ξ) - I.1.bubblingData.logScales I.1.exponent a I.1.center| ≤ 1 / 10 ^ 6)) ∧
  (∀ a, HasUniformDerivBounds 14 (fun _ : AdmissibleChart κ A CB r => ball (0 : RealFourSpace) 1) 1
    fun I ξ => I.1.bubblingData.logScales I.1.exponent a (I.1.chartMap ξ) - I.1.bubblingData.logScales I.1.exponent a I.1.center) ∧
  HasUniformDerivBounds 14 (fun _ : AdmissibleChart κ A CB r => ball (0 : RealFourSpace) 1) 1 (fun I ξ => I.1.bubblingData.interpolationWeight I.1.exponent (I.1.chartMap ξ)) ∧
  HasUniformDerivBounds 14 (fun _ : AdmissibleChart κ A CB r => ball (0 : RealFourSpace) 1) 1 (fun I ξ => I.1.bubblingData.widthCutoff I.1.exponent (I.1.chartMap ξ)) ∧
  HasUniformDerivBounds 14 (fun _ : AdmissibleChart κ A CB r => ball (0 : RealFourSpace) 1) 1
    (fun I ξ => I.1.bubblingData.potentialPerturbation I.1.exponent (BubblingData.height (I.1.chartMap ξ), I.1.bubblingData.baseDepth (I.1.chartMap ξ)) + 2 * Real.log I.1.centerHeight)

def UniformScaledCoframeBounds (κ A CB r : ℝ) : Prop := HasUniformDerivBounds 13 (fun I : AdmissibleChart κ A CB r => I.1.domain) 1 (fun I => I.1.scaledCoframe) ∧
  HasUniformDerivBounds 13 (fun I : AdmissibleChart κ A CB r => I.1.domain) 1 (fun I => I.1.scaledWidthShiftedCoframe) ∧
  HasUniformDerivBounds 14 (fun I : AdmissibleChart κ A CB r => I.1.domain) 1 (fun I => I.1.scaledPotential) ∧
  (∃ c > 0, ∀ I : AdmissibleChart κ A CB r, ∀ z ∈ I.1.domain, ∀ v, c * ‖v‖ ≤ ‖I.1.scaledCoframe z v‖ ∧ c * ‖v‖ ≤ ‖I.1.scaledWidthShiftedCoframe z v‖) ∧
  ∀ I : AdmissibleChart κ A CB r, (∀ ξ ∈ ball (0 : RealFourSpace) 1, I.1.scaledCoframe (I.1.initialParameter, ξ) = 1) ∧ ∀ z ∈ I.1.domain,
    (∀ᶠ w in 𝓝 z, I.1.scaledComplexSecondDerivMatrix w = coframeComplexSecondDeriv (fun y => I.1.scaledCoframe (w.1, y)) (fun y => I.1.scaledPotential (w.1, y)) w.2) ∧
    ∃ Φ, IsCoordinatePrimitive (fun y => I.1.scaledCoframe (z.1, y)) Φ z.2

theorem eventually_uniformScaledChartBounds [h : Fact ChartMapScalarBounds] (κ A CB : ℝ) (hCB : 1 ≤ CB) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), UniformScaledChartBounds κ A CB r := h.out κ A CB hCB
theorem eventually_uniformScaledCoframeBounds [h : Fact ChartCoframePotentialBounds] (κ A CB : ℝ) (hCB : 1 ≤ CB) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), UniformScaledCoframeBounds κ A CB r := h.out κ A CB hCB

theorem realFourSpaceToComplexPair_add_complexInlCLM (y : RealFourSpace) (t : ℂ) : realFourSpaceToComplexPair (y + complexInlCLM t) = ((realFourSpaceToComplexPair y).1 + t, (realFourSpaceToComplexPair y).2) := by
  rw [← complexPairCLE_symm_apply, map_add, complexPairCLE_symm_apply, complexPairCLE_symm_apply, complexInlCLM_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  exact Prod.ext rfl (add_zero _)

theorem height_baseMapLift (ψ : ℂ → ℂ) (x : RealFourSpace) : BubblingData.height (BubblingData.baseMapLift ψ x) = BubblingData.height x := by
  simp [BubblingData.height, BubblingData.baseMapLift, complexPairToRealFourSpace, realFourSpaceToComplexPair]

theorem realFourSpaceToComplexPair_baseMapLift (ψ : ℂ → ℂ) (x : RealFourSpace) : realFourSpaceToComplexPair (BubblingData.baseMapLift ψ x) = ((realFourSpaceToComplexPair x).1, ψ (realFourSpaceToComplexPair x).2) := by
  rw [BubblingData.baseMapLift, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem fderiv_height (x : RealFourSpace) : fderiv ℝ BubblingData.height x = -(piLpProj ℝ (0 : Fin 4)) := by
  have e : BubblingData.height = fun x => (-(piLpProj ℝ (0 : Fin 4))) x := by funext y; simp [BubblingData.height]
  rw [e]; exact (-(piLpProj ℝ (0 : Fin 4))).fderiv

theorem fderiv_complexInlCLM_eq_zero_of_add_invariant (f : RealFourSpace → ℝ) (hf : ∀ y t, f (y + complexInlCLM t) = f y) (x : RealFourSpace) (s : ℂ) : fderiv ℝ f x (complexInlCLM s) = 0 := by
  by_cases hd : DifferentiableAt ℝ f x
  · have h1 : HasFDerivAt (fun t => f (x + complexInlCLM t)) ((fderiv ℝ f x).comp complexInlCLM) 0 := by
      have hd' : HasFDerivAt f (fderiv ℝ f x) (x + complexInlCLM 0) := by simpa using hd.hasFDerivAt
      exact hd'.comp 0 ((complexInlCLM.hasFDerivAt).const_add x)
    have e : (fun t => f (x + complexInlCLM t)) = fun _ => f x := funext fun t => hf x t
    rw [e] at h1
    have := h1.unique (hasFDerivAt_const _ _)
    exact congrArg (fun T : ℂ →L[ℝ] ℝ => T s) this
  · rw [fderiv_zero_of_not_differentiableAt hd]; rfl

namespace ScaledCuspChart
variable (I : ScaledChart)

theorem scaling_eq_diagonalCLM : I.scaling = diagonalCLM (I.scale * I.centerHeight) I.scale := rfl
theorem scalingInv_eq_diagonalCLM : I.scalingInv = diagonalCLM (I.scale * I.centerHeight)⁻¹ I.scale⁻¹ := by
  rw [ScaledChart.scalingInv, diagonalCLM, mul_inv]

theorem localChart_add_complexInlCLM (ξ : RealFourSpace) (t : ℂ) : I.localChart (ξ + complexInlCLM t) = I.localChart ξ + complexInlCLM (((I.scale * I.centerHeight : ℝ) : ℂ) * t) := by
  simp only [ScaledChart.localChart, realFourSpaceToComplexPair_add_complexInlCLM]
  rw [complexInlCLM_apply, ← complexPairToRealFourSpace_add]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp <;> ring

theorem secondComplexCoord_localChart (ξ : RealFourSpace) : secondComplexCoord (I.localChart ξ) = (I.scale : ℂ) * secondComplexCoord ξ := by
  rw [secondComplexCoord_apply, secondComplexCoord_apply, ScaledChart.localChart, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem fderiv_localChart_complexInlCLM {ξ : RealFourSpace} (hd : DifferentiableAt ℝ I.localChart ξ) (s : ℂ) :
    fderiv ℝ I.localChart ξ (complexInlCLM s) = complexInlCLM (((I.scale * I.centerHeight : ℝ) : ℂ) * s) := by
  have h1 : HasFDerivAt (fun t : ℂ => I.localChart (ξ + complexInlCLM t)) ((fderiv ℝ I.localChart ξ).comp complexInlCLM) 0 := by
    have hd' : HasFDerivAt I.localChart (fderiv ℝ I.localChart ξ) (ξ + complexInlCLM 0) := by simpa using hd.hasFDerivAt
    exact hd'.comp 0 ((complexInlCLM.hasFDerivAt).const_add ξ)
  have h2 : HasFDerivAt (fun t : ℂ => I.localChart (ξ + complexInlCLM t)) ((I.scale * I.centerHeight : ℝ) • complexInlCLM) 0 := by
    have e : (fun t : ℂ => I.localChart (ξ + complexInlCLM t)) = fun t => I.localChart ξ + ((I.scale * I.centerHeight : ℝ) • complexInlCLM) t := by
      funext t; rw [localChart_add_complexInlCLM, smul_apply, ← map_smul, Complex.real_smul]
    rw [e]; exact (((I.scale * I.centerHeight : ℝ) • complexInlCLM).hasFDerivAt).const_add _
  have := congrArg (fun T : ℂ →L[ℝ] RealFourSpace => T s) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, smul_apply] at this
  rw [this, ← map_smul, Complex.real_smul]

theorem secondComplexCoord_fderiv_localChart {ξ : RealFourSpace} (hd : DifferentiableAt ℝ I.localChart ξ) (w : RealFourSpace) :
    secondComplexCoord (fderiv ℝ I.localChart ξ w) = (I.scale : ℂ) * secondComplexCoord w := by
  have h1 : HasFDerivAt (fun ξ => secondComplexCoord (I.localChart ξ)) (secondComplexCoord.comp (fderiv ℝ I.localChart ξ)) ξ :=
    secondComplexCoord.hasFDerivAt.comp ξ hd.hasFDerivAt
  have h2 : HasFDerivAt (fun ξ => secondComplexCoord (I.localChart ξ)) (I.scale • secondComplexCoord) ξ := by
    have e : (fun ξ => secondComplexCoord (I.localChart ξ)) = fun ξ => (I.scale • secondComplexCoord) ξ := by
      funext y; rw [secondComplexCoord_localChart, smul_apply, Complex.real_smul]
    rw [e]; exact (I.scale • secondComplexCoord).hasFDerivAt
  have := congrArg (fun T : RealFourSpace →L[ℝ] ℂ => T w) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply, smul_apply] at this
  rw [this, Complex.real_smul]

theorem baseChartData_baseDepth (σ : ℝ) (x : RealFourSpace) : (I.baseChartData σ).baseDepth x = I.bubblingData.baseDepth (BubblingData.baseMapLift I.complexChart x) := by
  show I.bubblingData.baseData.depth (I.complexChart (realFourSpaceToComplexPair x).2) = I.bubblingData.baseData.depth (realFourSpaceToComplexPair (BubblingData.baseMapLift I.complexChart x)).2
  rw [realFourSpaceToComplexPair_baseMapLift]

theorem baseChartData_widthAt (σ p : ℝ) (x : RealFourSpace) : (I.baseChartData σ).widthAt p x = I.bubblingData.widthAt p (BubblingData.baseMapLift I.complexChart x) := by
  show I.bubblingData.widthOfDepth p ((I.baseChartData σ).baseDepth x) = _
  rw [baseChartData_baseDepth]; rfl

theorem baseChartData_shiftedHeight (σ : ℝ) (x : RealFourSpace) : (I.baseChartData σ).shiftedHeight x = I.bubblingData.shiftedHeight (BubblingData.baseMapLift I.complexChart x) := by
  unfold BubblingData.shiftedHeight; rw [baseChartData_baseDepth, height_baseMapLift]

theorem baseChartData_interpolationWeight (σ p : ℝ) (x : RealFourSpace) : (I.baseChartData σ).interpolationWeight p x = I.bubblingData.interpolationWeight p (BubblingData.baseMapLift I.complexChart x) := by
  unfold BubblingData.interpolationWeight BubblingData.neckCutoff BubblingData.oppositeHeight; rw [baseChartData_widthAt, baseChartData_baseDepth, height_baseMapLift]; rfl

theorem baseChartData_widthCutoff (σ p : ℝ) (x : RealFourSpace) : (I.baseChartData σ).widthCutoff p x = I.bubblingData.widthCutoff p (BubblingData.baseMapLift I.complexChart x) := by
  unfold BubblingData.widthCutoff; rw [baseChartData_widthAt, baseChartData_shiftedHeight]

theorem baseChartData_widthAt_add_complexInlCLM (σ p : ℝ) (y : RealFourSpace) (t : ℂ) : (I.baseChartData σ).widthAt p (y + complexInlCLM t) = (I.baseChartData σ).widthAt p y := by
  show I.bubblingData.widthOfDepth p (I.bubblingData.baseData.depth (I.complexChart (realFourSpaceToComplexPair (y + complexInlCLM t)).2)) = I.bubblingData.widthOfDepth p (I.bubblingData.baseData.depth (I.complexChart (realFourSpaceToComplexPair y).2))
  rw [realFourSpaceToComplexPair_add_complexInlCLM]

theorem widthShiftedCoframe_baseChartData_complexInlCLM (σ p : ℝ) (x : RealFourSpace) (s : ℂ) : (I.baseChartData σ).widthShiftedCoframe p 0 x (complexInlCLM s) = complexInlCLM s := by
  have h0 := fderiv_complexInlCLM_eq_zero_of_add_invariant _ (baseChartData_widthAt_add_complexInlCLM I σ p) x s
  simp only [BubblingData.widthShiftedCoframe, BubblingData.coframe, add_apply, ofComplexCoords_apply, ContinuousLinearMap.comp_apply,
    firstComplexCoord_complexInlCLM, secondComplexCoord_complexInlCLM, map_zero, add_zero, smul_apply, h0, smul_zero, zero_apply]
  rw [complexInlCLM_apply, ← complexPairToRealFourSpace_add]; simp

theorem secondComplexCoord_widthShiftedCoframe_baseChartData (σ p : ℝ) (x y : RealFourSpace) : secondComplexCoord ((I.baseChartData σ).widthShiftedCoframe p 0 x y) =
    fderiv ℝ (fun w => I.complexCoordinate (σ, w)) (realFourSpaceToComplexPair x).2 (secondComplexCoord y) := by
  simp only [BubblingData.widthShiftedCoframe, BubblingData.coframe, map_add, secondComplexCoord_ofComplexCoords_apply, add_apply, ContinuousLinearMap.comp_apply,
    zero_apply, add_zero]
  rfl

theorem scaledWidthShiftedCoframe_eq (z : ℝ × RealFourSpace) : I.scaledWidthShiftedCoframe z = I.scalingInv ∘L (I.baseChartData z.1).widthShiftedCoframe I.exponent 0 (I.localChart z.2) ∘L fderiv ℝ I.localChart z.2 := rfl

theorem scaledWidthShiftedCoframe_complexInlCLM (hr : I.scale ≠ 0) (ha : I.centerHeight ≠ 0) {z : ℝ × RealFourSpace} (hd : DifferentiableAt ℝ I.localChart z.2) (s : ℂ) :
    I.scaledWidthShiftedCoframe z (complexInlCLM s) = complexInlCLM s := by
  rw [scaledWidthShiftedCoframe_eq]; simp only [ContinuousLinearMap.comp_apply]
  rw [fderiv_localChart_complexInlCLM I hd, widthShiftedCoframe_baseChartData_complexInlCLM, scalingInv_eq_diagonalCLM, diagonalCLM_complexInlCLM, ← mul_assoc, ← Complex.ofReal_mul,
    inv_mul_cancel₀ (mul_ne_zero hr ha)]; simp

theorem secondComplexCoord_scaledWidthShiftedCoframe (hr : I.scale ≠ 0) {z : ℝ × RealFourSpace} (hd : DifferentiableAt ℝ I.localChart z.2) (w : RealFourSpace) :
    secondComplexCoord (I.scaledWidthShiftedCoframe z w) = fderiv ℝ (fun y => I.complexCoordinate (z.1, y)) (realFourSpaceToComplexPair (I.localChart z.2)).2 (secondComplexCoord w) := by
  rw [scaledWidthShiftedCoframe_eq]; simp only [ContinuousLinearMap.comp_apply]
  rw [scalingInv_eq_diagonalCLM, secondComplexCoord_diagonalCLM, secondComplexCoord_widthShiftedCoframe_baseChartData, secondComplexCoord_fderiv_localChart I hd,
    show ((I.scale : ℂ) * secondComplexCoord w) = I.scale • secondComplexCoord w from (Complex.real_smul).symm, map_smul, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ hr]; simp

end ScaledCuspChart
end ScaledChartComparisonBounds
end MonopoleEquations
