import MonopoleEquations.ThinTubeGluing.BranchedCylinderChart
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric Complex
open scoped Real
noncomputable section
namespace MonopoleEquations
namespace BranchedChartPullback
open PlanarFieldEquations DeckPeriodicTubeSolutions

variable {x₀ : RealFourSpace} {y : RealFourSpace}

def chartDerivFactor (x₀ y : RealFourSpace) : ℂ := 2 / 3 * Complex.exp (-(1 / 3) * branchLog (baseArg x₀) (translatedCylinderPoint x₀ y))

def chartFDeriv (x₀ y : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  (Complex.reCLM ∘L ContinuousLinearMap.mul ℝ ℂ (chartDerivFactor x₀ y) ∘L complexProjection).smulRight (EuclideanSpace.single 0 1) +
  ((baseCoshRe x₀)⁻¹ • (EuclideanSpace.proj (1 : Fin 4) : RealFourSpace →L[ℝ] ℝ)).smulRight (EuclideanSpace.single 1 1) +
  (Complex.imCLM ∘L ContinuousLinearMap.mul ℝ ℂ (chartDerivFactor x₀ y) ∘L complexProjection).smulRight (EuclideanSpace.single 2 1) +
  ((baseCoshIm x₀)⁻¹ • (EuclideanSpace.proj (3 : Fin 4) : RealFourSpace →L[ℝ] ℝ)).smulRight (EuclideanSpace.single 3 1)

lemma pulledChart_eq_sum_single (x₀ y : RealFourSpace) : pulledChart x₀ y =
    (twoThirdsPowBranch (baseArg x₀) (translatedCylinderPoint x₀ y)).re • EuclideanSpace.single 0 1 + (x₀ 1 + y 1 * (baseCoshRe x₀)⁻¹) • EuclideanSpace.single 1 1 +
    (twoThirdsPowBranch (baseArg x₀) (translatedCylinderPoint x₀ y)).im • EuclideanSpace.single 2 1 + (x₀ 3 + y 3 * (baseCoshIm x₀)⁻¹) • EuclideanSpace.single 3 1 := by
  ext i; fin_cases i <;> simp [pulledChart, ofCoords, div_eq_mul_inv]

lemma hasFDerivAt_twoThirdsPowBranch_translatedCylinderPoint (hx : 3 ≤ threeHalvesRadius x₀) (hy : y ∈ ball (0 : RealFourSpace) 1) :
    HasFDerivAt (fun y => twoThirdsPowBranch (baseArg x₀) (translatedCylinderPoint x₀ y)) (ContinuousLinearMap.mul ℝ ℂ (chartDerivFactor x₀ y) ∘L complexProjection) y := by
  have h1 := ((hasDerivAt_twoThirdsPowBranch (translatedCylinderPoint_mem_branchHalfPlane hx hy)).hasFDerivAt).restrictScalars ℝ
  have h2 : HasFDerivAt (twoThirdsPowBranch (baseArg x₀)) (ContinuousLinearMap.mul ℝ ℂ (chartDerivFactor x₀ y)) (translatedCylinderPoint x₀ y) :=
    h1.congr_fderiv (ContinuousLinearMap.ext fun z => by simp [chartDerivFactor, mul_comm])
  exact h2.comp y ((complexProjection.hasFDerivAt).const_add (baseCylinderPoint x₀))

lemma hasFDerivAt_pulledChart (hx : 3 ≤ threeHalvesRadius x₀) (hy : y ∈ ball (0 : RealFourSpace) 1) : HasFDerivAt (pulledChart x₀) (chartFDeriv x₀ y) y := by
  have hU := hasFDerivAt_twoThirdsPowBranch_translatedCylinderPoint hx hy
  have hre := Complex.reCLM.hasFDerivAt.comp y hU
  have him := Complex.imCLM.hasFDerivAt.comp y hU
  have h1 : HasFDerivAt (fun y : RealFourSpace => x₀ 1 + y 1 * (baseCoshRe x₀)⁻¹)
      ((baseCoshRe x₀)⁻¹ • (EuclideanSpace.proj (1 : Fin 4) : RealFourSpace →L[ℝ] ℝ)) y :=
    (((EuclideanSpace.proj (1 : Fin 4) : RealFourSpace →L[ℝ] ℝ).hasFDerivAt).mul_const (baseCoshRe x₀)⁻¹).const_add _
  have h3 : HasFDerivAt (fun y : RealFourSpace => x₀ 3 + y 3 * (baseCoshIm x₀)⁻¹)
      ((baseCoshIm x₀)⁻¹ • (EuclideanSpace.proj (3 : Fin 4) : RealFourSpace →L[ℝ] ℝ)) y :=
    (((EuclideanSpace.proj (3 : Fin 4) : RealFourSpace →L[ℝ] ℝ).hasFDerivAt).mul_const (baseCoshIm x₀)⁻¹).const_add _
  have := (((hre.smul_const (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))).add
    (h1.smul_const (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)))).add
    (him.smul_const (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)))).add
    (h3.smul_const (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)))
  have e : pulledChart x₀ = fun y => (twoThirdsPowBranch (baseArg x₀) (translatedCylinderPoint x₀ y)).re • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) +
      (x₀ 1 + y 1 * (baseCoshRe x₀)⁻¹) • EuclideanSpace.single 1 1 +
      (twoThirdsPowBranch (baseArg x₀) (translatedCylinderPoint x₀ y)).im • EuclideanSpace.single 2 1 + (x₀ 3 + y 3 * (baseCoshIm x₀)⁻¹) • EuclideanSpace.single 3 1 :=
    funext (pulledChart_eq_sum_single x₀)
  rw [e]; exact this

lemma frameChange_spinFrameChange (x₀ y : RealFourSpace) : SpinGaugeMonoid.frameChange (spinFrameChange x₀) y = leftRightMulCLM (quaternionExpJ (-(chartBranchArg x₀ y / 4))) (quaternionExpJ (chartBranchArg x₀ y / 4)) := by
  simp only [SpinGaugeMonoid.frameChange, spinFrameChange, star_rotationLift_one, star_quaternionExpJ, neg_neg]
  congr 2 <;> ring

lemma orthonormalFrame_apply (x v : RealFourSpace) (i : Fin 4) : branchedCoverMetric.orthonormalFrame x v i = branchedCoverMetric.frameScales (planeComplexCoord x) i * v i := by
  simp [WarpedMetric.orthonormalFrame]

lemma warpedFrame_apply (a b : ℝ) (y v : RealFourSpace) (i : Fin 4) : warpedFrame a b y v i = warpedFrameDiag a b y i * v i := by
  rw [warpedFrame_eq_diagonalMap]; simp

lemma chartFDeriv_comp_complexCoordFrame_eq (hx : 3 ≤ threeHalvesRadius x₀) (hy : y ∈ ball (0 : RealFourSpace) 1) :
    chartFDeriv x₀ y ∘L complexCoordFrame x₀ y = branchedCoverMetric.orthonormalFrame (pulledChart x₀ y) ∘L SpinGaugeMonoid.frameChange (spinFrameChange x₀) y := by
  have hU : chartDerivFactor x₀ y = ((Real.exp (-branchedCoverMetric.logConformalFactor (planeComplexCoord (pulledChart x₀ y))) : ℝ) : ℂ) *
      Complex.exp ((((-(chartBranchArg x₀ y / 2)) : ℝ) : ℂ) * I) := branchDeriv_eq_polar hx hy
  have hP := firstFiberWarp_pulledChart hx hy
  have hQ := secondFiberWarp_pulledChart hx hy
  have hp : 0 < baseCoshRe x₀ := Real.cosh_pos _
  have hq : 0 < baseCoshIm x₀ := Real.cosh_pos _
  have hP0 := Real.cosh_pos ((baseCylinderPoint x₀).re + y 0)
  have hQ0 := Real.cosh_pos ((baseCylinderPoint x₀).im + y 2)
  have hre : (chartDerivFactor x₀ y).re = Real.exp (-branchedCoverMetric.logConformalFactor (planeComplexCoord (pulledChart x₀ y))) * Real.cos (chartBranchArg x₀ y / 2) := by
    rw [hU, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have him : (chartDerivFactor x₀ y).im = -(Real.exp (-branchedCoverMetric.logConformalFactor (planeComplexCoord (pulledChart x₀ y))) * Real.sin (chartBranchArg x₀ y / 2)) := by
    rw [hU, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Real.sin_neg, mul_neg]
  ext v i
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, orthonormalFrame_apply, frameChange_spinFrameChange, leftRightMulCLM_quaternionExpJ]
  fin_cases i
  · simp [chartFDeriv, complexCoordFrame, warpedFrame_apply, warpedFrameDiag, complexProjection_apply, WarpedMetric.frameScales, Complex.mul_re, hre, him]
    ring
  · simp [chartFDeriv, complexCoordFrame, warpedFrame_apply, warpedFrameDiag, WarpedMetric.frameScales, hP, coshMulSechAdd, sech, baseCoshRe]
    field_simp
  · simp [chartFDeriv, complexCoordFrame, warpedFrame_apply, warpedFrameDiag, complexProjection_apply, WarpedMetric.frameScales, Complex.mul_im, hre, him]
    ring
  · simp [chartFDeriv, complexCoordFrame, warpedFrame_apply, warpedFrameDiag, WarpedMetric.frameScales, hQ, coshMulSechAdd, sech, baseCoshIm]
    field_simp
end BranchedChartPullback
end MonopoleEquations
