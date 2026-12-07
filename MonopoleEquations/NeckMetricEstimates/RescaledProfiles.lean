import MonopoleEquations.NeckMetricEstimates.HeightDepthRatios
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ChartRescaling
open MonopoleEquations.BubbleGluing IsSmoothNearCalculus UniformDerivBoundsComposition

def rescaledPotential (I : ScaledChart) (t : ℝ × ℝ) : ℝ := I.bubblingData.potentialPerturbation I.exponent (I.centerHeight * t.1, (I.bubblingData.constants.lengthOffset + I.centreBaseDepth) * t.2 - I.bubblingData.constants.lengthOffset) +
  2 * Real.log I.centerHeight - 2 * Real.log I.bubblingData.constants.lengthOffset
def rescaledLogWidthRatio (I : ScaledChart) (t : ℝ × ℝ) : ℝ :=
  Real.log (I.bubblingData.widthOfDepth I.exponent ((I.bubblingData.constants.lengthOffset + I.centreBaseDepth) * t.2 - I.bubblingData.constants.lengthOffset)) - Real.log (I.bubblingData.widthOfDepth I.exponent I.centreBaseDepth)
def rescaledDepthCutoff (I : ScaledChart) (t : ℝ × ℝ) : ℝ := I.bubblingData.depthCutoff ((I.bubblingData.constants.lengthOffset + I.centreBaseDepth) * t.2 - I.bubblingData.constants.lengthOffset)

def logWidthRatio (I : ScaledChart) (ζ : RealFourSpace) : ℝ := rescaledLogWidthRatio I (heightDepthRatios I ζ)
def inverseWidthRatio (I : ScaledChart) (ζ : RealFourSpace) : ℝ := Real.exp (-logWidthRatio I ζ)
def heightDivWidth (I : ScaledChart) (ζ : RealFourSpace) : ℝ := I.centerHeight / I.bubblingData.widthAt I.exponent I.center * (heightRatio I ζ * inverseWidthRatio I ζ)
def depthDivWidth (I : ScaledChart) (ζ : RealFourSpace) : ℝ := (I.bubblingData.constants.lengthOffset + I.centreBaseDepth) / I.bubblingData.widthAt I.exponent I.center * (shiftedDepthRatio I ζ * inverseWidthRatio I ζ) -
  I.bubblingData.constants.lengthOffset / I.bubblingData.widthAt I.exponent I.center * inverseWidthRatio I ζ
def oneSubDepthSubHeightDivWidth (I : ScaledChart) (ζ : RealFourSpace) : ℝ := 1 - depthDivWidth I ζ - heightDivWidth I ζ

variable {κ A CB ρ₀ : ℝ}

section
variable {I : ScaledChart} (hB : BaseConditions κ A CB I) (ζ : RealFourSpace)
include hB

theorem lengthOffset_add_centreBaseDepth_pos : 0 < I.bubblingData.constants.lengthOffset + I.centreBaseDepth := by linarith [hB.one_le_lengthOffset, hB.centreBaseDepth_nonneg_le.1]
theorem centerHeight_pos : 0 < I.centerHeight := by linarith [hB.chartConstant_le_centerHeight, hB.one_le_chartConstant]
theorem widthAt_pos (x : RealFourSpace) : 0 < I.bubblingData.widthAt I.exponent x := widthOfDepth_pos _ _ _ hB.lowerConstant_pos

theorem rescaledPotential_heightDepthRatios_eq : rescaledPotential I (heightDepthRatios I ζ) = I.bubblingData.potentialPerturbation I.exponent (BubblingData.height (liftedUnscaledChart I ζ), I.bubblingData.baseDepth (liftedUnscaledChart I ζ)) + 2 * Real.log I.centerHeight -
    2 * Real.log I.bubblingData.constants.lengthOffset := by
  simp only [rescaledPotential, heightDepthRatios, heightRatio, shiftedDepthRatio]
  rw [mul_div_cancel₀ _ (centerHeight_pos hB).ne', mul_div_cancel₀ _ (lengthOffset_add_centreBaseDepth_pos hB).ne', add_sub_cancel_left]

theorem logWidthRatio_eq : logWidthRatio I ζ = Real.log (I.bubblingData.widthAt I.exponent (liftedUnscaledChart I ζ)) - Real.log (I.bubblingData.widthAt I.exponent I.center) := by
  simp only [logWidthRatio, rescaledLogWidthRatio, heightDepthRatios, shiftedDepthRatio]
  rw [mul_div_cancel₀ _ (lengthOffset_add_centreBaseDepth_pos hB).ne', add_sub_cancel_left]
  rfl

theorem rescaledDepthCutoff_heightDepthRatios_eq : rescaledDepthCutoff I (heightDepthRatios I ζ) = I.bubblingData.depthCutoff (I.bubblingData.baseDepth (liftedUnscaledChart I ζ)) := by
  simp only [rescaledDepthCutoff, heightDepthRatios, shiftedDepthRatio]
  rw [mul_div_cancel₀ _ (lengthOffset_add_centreBaseDepth_pos hB).ne', add_sub_cancel_left]

theorem inverseWidthRatio_eq : inverseWidthRatio I ζ = I.bubblingData.widthAt I.exponent I.center / I.bubblingData.widthAt I.exponent (liftedUnscaledChart I ζ) := by
  rw [inverseWidthRatio, logWidthRatio_eq hB, neg_sub, Real.exp_sub, Real.exp_log (widthAt_pos hB _), Real.exp_log (widthAt_pos hB _)]

theorem heightDivWidth_eq : heightDivWidth I ζ = BubblingData.height (liftedUnscaledChart I ζ) / I.bubblingData.widthAt I.exponent (liftedUnscaledChart I ζ) := by
  have h1 := (centerHeight_pos hB).ne'
  have h2 := (widthAt_pos hB I.center).ne'
  have h3 := (widthAt_pos hB (liftedUnscaledChart I ζ)).ne'
  rw [heightDivWidth, inverseWidthRatio_eq hB, heightRatio]
  field_simp

theorem depthDivWidth_eq : depthDivWidth I ζ = I.bubblingData.baseDepth (liftedUnscaledChart I ζ) / I.bubblingData.widthAt I.exponent (liftedUnscaledChart I ζ) := by
  have h1 := (lengthOffset_add_centreBaseDepth_pos hB).ne'
  have h2 := (widthAt_pos hB I.center).ne'
  have h3 := (widthAt_pos hB (liftedUnscaledChart I ζ)).ne'
  rw [depthDivWidth, inverseWidthRatio_eq hB, shiftedDepthRatio]
  field_simp
  ring

theorem oneSubDepthSubHeightDivWidth_eq : oneSubDepthSubHeightDivWidth I ζ = I.bubblingData.oppositeHeight I.exponent (liftedUnscaledChart I ζ) / I.bubblingData.widthAt I.exponent (liftedUnscaledChart I ζ) := by
  have h3 := (widthAt_pos hB (liftedUnscaledChart I ζ)).ne'
  rw [oneSubDepthSubHeightDivWidth, heightDivWidth_eq hB, depthDivWidth_eq hB]
  simp only [BubblingData.oppositeHeight]
  field_simp

end

end MonopoleEquations.ChartRescaling
