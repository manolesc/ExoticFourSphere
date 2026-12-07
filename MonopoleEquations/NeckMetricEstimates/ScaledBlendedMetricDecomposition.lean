import MonopoleEquations.NeckMetricEstimates.ScaledCuspChartLogScales
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ScaledChartComparisonBounds
open HolomorphicMapRealForm BubbleGluing

theorem comp_smul_add_smul_comp (T X Y : RealFourSpace →L[ℝ] RealFourSpace) (a b : ℝ) :
    T ∘L (a • X + b • Y) ∘L T = a • (T ∘L X ∘L T) + b • (T ∘L Y ∘L T) := by
  ext1 v; simp

theorem inv_sq_smul_complexSymmProduct_comp (a : ℝ) (Q : RealFourSpace →L[ℝ] ℝ) (E : RealFourSpace →L[ℝ] RealFourSpace) :
    (a ^ 2)⁻¹ • complexSymmProduct (Q ∘L E) (Q ∘L E) = complexSymmProduct ((a⁻¹ • Q) ∘L E) ((a⁻¹ • Q) ∘L E) := by
  rw [ContinuousLinearMap.smul_comp, complexSymmProduct_smul_smul, ← sq, inv_pow]

namespace ScaledCuspChart
variable (J : ScaledChart)

def normalPart (w : ℝ × RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  complexSymmProduct (normalCovectorDivWidth J w.2 ∘L (J.scaledWidthShiftedCoframe w).inverse) (normalCovectorDivWidth J w.2 ∘L (J.scaledWidthShiftedCoframe w).inverse) +
    complexSymmProduct (fderivLogScales J 1 w.2 ∘L (J.scaledWidthShiftedCoframe w).inverse) (fderivLogScales J 1 w.2 ∘L (J.scaledWidthShiftedCoframe w).inverse)

theorem scaledBlendedMetricMatrix_eq_weighted_add (hN : J.bubblingData.NumericalHypotheses) (hP : ProfileJetBounds) {w : ℝ × RealFourSpace} (σ' : ℝ) (hd : DifferentiableAt ℝ J.localChart w.2)
    (hinvφ : (fderiv ℝ J.localChart w.2).IsInvertible) (hE : (J.scaledWidthShiftedCoframe w).IsInvertible) (hr0 : J.scale ≠ 0) (ha0 : J.centerHeight ≠ 0)
    (hPt : (J.baseChartData σ').IsRegularPoint J.exponent 0 (J.localChart w.2)) :
    J.scaledBlendedMetricMatrix w = J.bubblingData.interpolationWeight J.exponent (J.chartMap w.2) • J.scaledComplexSecondDerivMatrix w + (1 - J.bubblingData.interpolationWeight J.exponent (J.chartMap w.2)) • normalPart J w := by
  have hTT : ∀ v, J.scaling (J.scalingInv v) = v := fun v => by
    rw [scaling_eq_diagonalCLM, scalingInv_eq_diagonalCLM]; exact diagonalCLM_apply_diagonalCLM_inv (mul_ne_zero hr0 ha0) hr0 v
  have hTi : Function.Injective J.scaling := by rw [scaling_eq_diagonalCLM]; exact diagonalCLM_injective (mul_ne_zero hr0 ha0) hr0
  have hid := (isInvertible_and_inverse_comp_of_eq_comp hTT hTi hE hinvφ (scaledWidthShiftedCoframe_eq J w)).2
  obtain ⟨h1, h2⟩ := normalCovectorDivWidth_eq_and_fderivLogScales_one_eq J hN hP σ' hd hPt
  set x := J.localChart w.2
  set E' := ((J.baseChartData w.1).widthShiftedCoframe J.exponent 0 x).inverse
  set P := (J.baseChartData w.1).widthCutoff J.exponent x • fderiv ℝ ((J.baseChartData w.1).widthAt J.exponent) x - fderiv ℝ (J.baseChartData w.1).shiftedHeight x
  set Q := fderiv ℝ ((J.baseChartData w.1).baseDepth) x
  have hHN : (J.baseChartData w.1).neckMetricMatrix J.exponent 0 x = (((J.baseChartData w.1).widthAt J.exponent x) ^ 2)⁻¹ • complexSymmProduct (P ∘L E') (P ∘L E') +
      ((J.bubblingData.constants.lengthOffset + (J.baseChartData w.1).baseDepth x) ^ 2)⁻¹ • complexSymmProduct (Q ∘L E') (Q ∘L E') := rfl
  have hze : (J.baseChartData w.1).interpolationWeight J.exponent x = J.bubblingData.interpolationWeight J.exponent (J.chartMap w.2) := baseChartData_interpolationWeight J w.1 J.exponent x
  have hHm : J.scaledBlendedMetricMatrix w = J.scaling ∘L ((J.baseChartData w.1).interpolationWeight J.exponent x • (J.baseChartData w.1).complexSecondDerivMatrix J.exponent 0 x +
      (1 - (J.baseChartData w.1).interpolationWeight J.exponent x) • (J.baseChartData w.1).neckMetricMatrix J.exponent 0 x) ∘L J.scaling := rfl
  have hHl : J.scaledComplexSecondDerivMatrix w = J.scaling ∘L (J.baseChartData w.1).complexSecondDerivMatrix J.exponent 0 x ∘L J.scaling := rfl
  have hl : ∀ R : RealFourSpace →L[ℝ] ℝ, (R ∘L E') ∘L J.scaling = (R ∘L fderiv ℝ J.localChart w.2) ∘L (J.scaledWidthShiftedCoframe w).inverse := by
    intro R; rw [ContinuousLinearMap.comp_assoc, hid, ContinuousLinearMap.comp_assoc]
  rw [hHm, comp_smul_add_smul_comp, ← hHl, hze, hHN, comp_smul_add_smul_comp, scaling_eq_diagonalCLM, diagonalCLM_conj_complexSymmProduct, diagonalCLM_conj_complexSymmProduct, ← scaling_eq_diagonalCLM, hl, hl, inv_sq_smul_complexSymmProduct_comp, inv_sq_smul_complexSymmProduct_comp]
  have h1' : ((J.baseChartData w.1).widthAt J.exponent x)⁻¹ • (P ∘L fderiv ℝ J.localChart w.2) = normalCovectorDivWidth J w.2 := h1
  have h2' : (J.bubblingData.constants.lengthOffset + (J.baseChartData w.1).baseDepth x)⁻¹ • (Q ∘L fderiv ℝ J.localChart w.2) = fderivLogScales J 1 w.2 := h2
  rw [h1', h2']; rfl

end ScaledCuspChart
end ScaledChartComparisonBounds
end MonopoleEquations
