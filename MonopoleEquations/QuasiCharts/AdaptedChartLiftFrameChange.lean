import MonopoleEquations.QuasiCharts.RotatedBranchCoordinate
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace BranchedCoverChartLift
open TubeModelGeometry

theorem evenCoordsToComplex_re (w : RealFourSpace) : (evenCoordsToComplex w).re = w 0 := rfl
theorem evenCoordsToComplex_im (w : RealFourSpace) : (evenCoordsToComplex w).im = w 2 := rfl

variable [Fact BranchedCoverMetricProperties] [Fact ModelDataCompatibility] [Fact IsRadialChange] [Fact ArgumentFormProperties]

theorem modelCoord_comp_adaptedChartLift_eventuallyEq (k : ℤ) (l ε : ℝ) {β : ℝ} {x : RealFourSpace} (hx : x ∈ slitSector β) :
    (modelCoord k (modelCoordinateInv (threeHalvesPowBranch β x)) ∘ adaptedChartLift k l ε β) =ᶠ[𝓝 x]
      fun y => (WithLp.toLp 2 ![(threeHalvesPowBranch β y).re, l⁻¹ * y 1 + k * argBranch β x, (threeHalvesPowBranch β y).im, ε⁻¹ * y 3] : RealFourSpace) := by
  have hc : ContinuousAt (argBranch β) x := (contDiffAt_argBranch hx).continuousAt
  have h2 : ∀ᶠ y in 𝓝 x, |argBranch β y - argBranch β x| < π / 2 := by
    have := hc.eventually (Metric.ball_mem_nhds (argBranch β x) (by positivity : (0:ℝ) < π / 2))
    filter_upwards [this] with y hy
    rwa [Real.dist_eq] at hy
  filter_upwards [(isOpen_slitSector β).mem_nhds hx, h2] with y hy hd
  have hpx := evenCoordsToComplex_ne_zero_of_mem_slitSector hx
  have hpy := evenCoordsToComplex_ne_zero_of_mem_slitSector hy
  have hzx : threeHalvesPowBranch β x ≠ 0 := threeHalvesPowBranch_ne_zero hpx
  have hzy : threeHalvesPowBranch β y ≠ 0 := threeHalvesPowBranch_ne_zero hpy
  have harg : Complex.arg (modelCoordinateInv (threeHalvesPowBranch β y) / modelCoordinateInv (threeHalvesPowBranch β x)) = 3 / 2 * (argBranch β y - argBranch β x) := by
    obtain ⟨r, hr, hr'⟩ := exists_pos_modelCoordinateInv_eq_mul hzy
    obtain ⟨s, hs, hs'⟩ := exists_pos_modelCoordinateInv_eq_mul hzx
    rw [hr', hs', mul_div_mul_comm, ← Complex.ofReal_div, Complex.arg_real_mul _ (div_pos hr hs)]
    exact arg_threeHalvesPowBranch_div β hpx hpy hd
  apply realFourSpace_ext_of_evenCoordsToComplex_eq
  · rw [Function.comp_apply, evenCoordsToComplex_modelCoord, evenCoordsToComplex_adaptedChartLift, modelCoordinate_modelCoordinateInv hzy, evenCoordsToComplex_toLp]
  · show (adaptedChartLift k l ε β y) 1 - 2 * k / 3 * (Complex.arg (evenCoordsToComplex (adaptedChartLift k l ε β y) / modelCoordinateInv (threeHalvesPowBranch β x)) -
      cutoffArgSubStep (evenCoordsToComplex (adaptedChartLift k l ε β y))) = l⁻¹ * y 1 + k * argBranch β x
    rw [evenCoordsToComplex_adaptedChartLift, adaptedChartLift_apply_one, harg]; ring
  · show (adaptedChartLift k l ε β y) 3 = ε⁻¹ * y 3
    rw [adaptedChartLift_apply_three]; ring

theorem frameChange_adaptedChartLift [Fact AdaptedChartFrameProperties] (k : ℤ) {l ε : ℝ} (hl : 0 < l) (hε : 0 < ε) {β : ℝ} {x : RealFourSpace}
    (hx : x ∈ slitSector β) : frameChange PlanarFieldEquations.branchedCoverMetric.orthonormalFrame (adaptedFrame k l ε) (adaptedChartLift k l ε β) x = evenPlaneRotation (argBranch β x / 2) := by
  have hpx := evenCoordsToComplex_ne_zero_of_mem_slitSector hx
  have hzx : threeHalvesPowBranch β x ≠ 0 := threeHalvesPowBranch_ne_zero hpx
  have hζ : modelCoordinateInv (threeHalvesPowBranch β x) ≠ 0 := modelCoordinateInv_ne_zero hzx
  have hpz' : evenCoordsToComplex (adaptedChartLift k l ε β x) = modelCoordinateInv (threeHalvesPowBranch β x) := evenCoordsToComplex_adaptedChartLift k l ε β x
  have hUA : adaptedChartLift k l ε β x ∈ adaptedDomain := by show evenCoordsToComplex _ ≠ 0; rw [hpz']; exact hζ
  have hsl : evenCoordsToComplex (adaptedChartLift k l ε β x) / modelCoordinateInv (threeHalvesPowBranch β x) ∈ Complex.slitPlane := by
    rw [hpz', div_self hζ]; exact Complex.one_mem_slitPlane
  obtain ⟨hPsm, -⟩ := (((Fact.out : AdaptedChartFrameProperties) k).1 _ hUA).2.2 _ hsl
  have H := ((Fact.out : AdaptedChartFrameProperties) k).2.2.2.2.2 l ε hl hε
  have hE : (adaptedFrame k l ε (adaptedChartLift k l ε β x)).IsInvertible := H.1.isInvertible _ hUA
  have hApz : evenCoordsToComplex (modelCoord k (modelCoordinateInv (threeHalvesPowBranch β x)) (adaptedChartLift k l ε β x)) = threeHalvesPowBranch β x := by rw [evenCoordsToComplex_modelCoord, hpz', modelCoordinate_modelCoordinateInv hzx]
  have hPUA : modelCoord k (modelCoordinateInv (threeHalvesPowBranch β x)) (adaptedChartLift k l ε β x) ∈ adaptedDomain := by
    show evenCoordsToComplex _ ≠ 0; rw [hApz]; exact hzx
  have hA : (scaledModelFrame l ε (modelCoord k (modelCoordinateInv (threeHalvesPowBranch β x)) (adaptedChartLift k l ε β x))).IsInvertible := H.2.2.1.isInvertible _ hPUA
  have hcg1 := ((H.2.2.2.2 _ hUA).2.1 _ hsl).2
  have hdP : DifferentiableAt ℝ (modelCoord k (modelCoordinateInv (threeHalvesPowBranch β x))) (adaptedChartLift k l ε β x) :=
    hPsm.self_of_nhds.differentiableAt (by simp)
  have hdL : DifferentiableAt ℝ (adaptedChartLift k l ε β) x := (contDiffAt_adaptedChartLift k l ε hx).differentiableAt (by simp)
  have hchain := fderiv_comp x hdP hdL
  have hM := hasFDerivAt_toLp_four (fun y => (threeHalvesPowBranch β y).re) (fun y => l⁻¹ * y 1 + k * argBranch β x) (fun y => (threeHalvesPowBranch β y).im)
    (fun y => ε⁻¹ * y 3) _ _ _ _ (Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_threeHalvesPowBranch hx))
    ((((piLpProj ℝ 1 : RealFourSpace →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul l⁻¹).add_const _)
    (Complex.imCLM.hasFDerivAt.comp x (hasFDerivAt_threeHalvesPowBranch hx))
    (((piLpProj ℝ 3 : RealFourSpace →L[ℝ] ℝ).hasFDerivAt (x := x)).const_mul ε⁻¹)
  have hfd := ((modelCoord_comp_adaptedChartLift_eventuallyEq k l ε hx).fderiv_eq).trans hM.fderiv
  have hσ : (PlanarFieldEquations.warpedMetric 0).logConformalFactor = logConformalFactor := (Fact.out : ModelDataCompatibility).2.2.1
  have hd : deriv (rotatedBranchCoord β) (evenCoordsToComplex x) = (Real.exp (PlanarFieldEquations.branchedCoverMetric.logConformalFactor (PlanarFieldEquations.planeComplexCoord x) - logConformalFactor (threeHalvesPowBranch β x)) : ℂ) *
      Complex.exp ((argBranch β x / 2 : ℝ) * Complex.I) := by
    have := (conformalCoordChange_rotatedBranchCoord β).deriv_eq (evenCoordsToComplex x) hx; rw [hσ] at this; exact this
  have hdre : (deriv (rotatedBranchCoord β) (evenCoordsToComplex x)).re = Real.exp (PlanarFieldEquations.branchedCoverMetric.logConformalFactor (PlanarFieldEquations.planeComplexCoord x) - logConformalFactor (threeHalvesPowBranch β x)) * Real.cos (argBranch β x / 2) := by
    rw [hd]; generalize argBranch β x / 2 = θ
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]; ring
  have hdim : (deriv (rotatedBranchCoord β) (evenCoordsToComplex x)).im = Real.exp (PlanarFieldEquations.branchedCoverMetric.logConformalFactor (PlanarFieldEquations.planeComplexCoord x) - logConformalFactor (threeHalvesPowBranch β x)) * Real.sin (argBranch β x / 2) := by
    rw [hd]; generalize argBranch β x / 2 = θ
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]; ring
  have hP : PlanarFieldEquations.branchedCoverMetric.firstFiberWarp (PlanarFieldEquations.planeComplexCoord x) = coshReWeight (threeHalvesPowBranch β x) := by
    rw [show PlanarFieldEquations.branchedCoverMetric.firstFiberWarp (PlanarFieldEquations.planeComplexCoord x) = (PlanarFieldEquations.warpedMetric 0).firstFiberWarp (rotatedBranchCoord β (evenCoordsToComplex x)) from (conformalCoordChange_rotatedBranchCoord β).firstFiberWarp_eq (evenCoordsToComplex x) hx,
      (Fact.out : ModelDataCompatibility).2.2.2.1]; rfl
  have hQ : PlanarFieldEquations.branchedCoverMetric.secondFiberWarp (PlanarFieldEquations.planeComplexCoord x) = coshImWeight (threeHalvesPowBranch β x) := by
    rw [show PlanarFieldEquations.branchedCoverMetric.secondFiberWarp (PlanarFieldEquations.planeComplexCoord x) = (PlanarFieldEquations.warpedMetric 0).secondFiberWarp (rotatedBranchCoord β (evenCoordsToComplex x)) from (conformalCoordChange_rotatedBranchCoord β).secondFiberWarp_eq (evenCoordsToComplex x) hx,
      (Fact.out : ModelDataCompatibility).2.2.2.2.1]; rfl
  have key : fderiv ℝ (modelCoord k (modelCoordinateInv (threeHalvesPowBranch β x)) ∘ adaptedChartLift k l ε β) x ∘L PlanarFieldEquations.branchedCoverMetric.orthonormalFrame x =
      scaledModelFrame l ε (modelCoord k (modelCoordinateInv (threeHalvesPowBranch β x)) (adaptedChartLift k l ε β x)) ∘L evenPlaneRotation (argBranch β x / 2) := by
    rw [hfd]
    refine ContinuousLinearMap.ext fun v => ?_
    ext i; fin_cases i
    · simp [scaledModelFrame, hApz, evenPlaneRotation_apply, evenCoordsToComplexCLM_apply, PlanarFieldEquations.WarpedMetric.orthonormalFrame, PlanarFieldEquations.WarpedMetric.frameScales, Complex.mul_re, hdre, hdim, evenCoordsToComplex_re, evenCoordsToComplex_im,
        Real.exp_sub, Real.exp_neg]
      field_simp
    · simp [scaledModelFrame, hApz, evenPlaneRotation_apply, PlanarFieldEquations.WarpedMetric.orthonormalFrame, PlanarFieldEquations.WarpedMetric.frameScales, hP]; ring
    · simp [scaledModelFrame, hApz, evenPlaneRotation_apply, evenCoordsToComplexCLM_apply, PlanarFieldEquations.WarpedMetric.orthonormalFrame, PlanarFieldEquations.WarpedMetric.frameScales, Complex.mul_im, hdre, hdim, evenCoordsToComplex_re, evenCoordsToComplex_im,
        Real.exp_sub, Real.exp_neg]
      field_simp
    · simp [scaledModelFrame, hApz, evenPlaneRotation_apply, PlanarFieldEquations.WarpedMetric.orthonormalFrame, PlanarFieldEquations.WarpedMetric.frameScales, hQ]; ring
  have hEinv : (adaptedFrame k l ε (adaptedChartLift k l ε β x)).inverse =
      (scaledModelFrame l ε (modelCoord k (modelCoordinateInv (threeHalvesPowBranch β x)) (adaptedChartLift k l ε β x))).inverse ∘L
        fderiv ℝ (modelCoord k (modelCoordinateInv (threeHalvesPowBranch β x))) (adaptedChartLift k l ε β x) := by
    have h1 : (scaledModelFrame l ε (modelCoord k (modelCoordinateInv (threeHalvesPowBranch β x)) (adaptedChartLift k l ε β x))).inverse ∘L
        fderiv ℝ (modelCoord k (modelCoordinateInv (threeHalvesPowBranch β x))) (adaptedChartLift k l ε β x) ∘L adaptedFrame k l ε (adaptedChartLift k l ε β x) = 1 := hcg1
    calc (adaptedFrame k l ε (adaptedChartLift k l ε β x)).inverse
        = ((scaledModelFrame l ε (modelCoord k (modelCoordinateInv (threeHalvesPowBranch β x)) (adaptedChartLift k l ε β x))).inverse ∘L
            fderiv ℝ (modelCoord k (modelCoordinateInv (threeHalvesPowBranch β x))) (adaptedChartLift k l ε β x) ∘L adaptedFrame k l ε (adaptedChartLift k l ε β x)) ∘L
            (adaptedFrame k l ε (adaptedChartLift k l ε β x)).inverse := by rw [h1]; rfl
      _ = ((scaledModelFrame l ε (modelCoord k (modelCoordinateInv (threeHalvesPowBranch β x)) (adaptedChartLift k l ε β x))).inverse ∘L
            fderiv ℝ (modelCoord k (modelCoordinateInv (threeHalvesPowBranch β x))) (adaptedChartLift k l ε β x)) ∘L
            (adaptedFrame k l ε (adaptedChartLift k l ε β x) ∘L (adaptedFrame k l ε (adaptedChartLift k l ε β x)).inverse) := by
          simp only [ContinuousLinearMap.comp_assoc]
      _ = _ := by rw [hE.self_comp_inverse]; rfl
  show (adaptedFrame k l ε (adaptedChartLift k l ε β x)).inverse ∘L fderiv ℝ (adaptedChartLift k l ε β) x ∘L PlanarFieldEquations.branchedCoverMetric.orthonormalFrame x = _
  rw [hEinv]
  calc _ = (scaledModelFrame l ε (modelCoord k (modelCoordinateInv (threeHalvesPowBranch β x)) (adaptedChartLift k l ε β x))).inverse ∘L
        (fderiv ℝ (modelCoord k (modelCoordinateInv (threeHalvesPowBranch β x)) ∘ adaptedChartLift k l ε β) x ∘L PlanarFieldEquations.branchedCoverMetric.orthonormalFrame x) := by
        rw [hchain]; simp only [ContinuousLinearMap.comp_assoc]
    _ = _ := by rw [key, ← ContinuousLinearMap.comp_assoc, hA.inverse_comp_self]; rfl

end BranchedCoverChartLift
end MonopoleEquations
