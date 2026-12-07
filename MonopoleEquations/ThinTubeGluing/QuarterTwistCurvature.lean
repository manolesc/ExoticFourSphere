import MonopoleEquations.ThinTubeGluing.WarpedMetricConnectionForm
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace WarpedMetricOutsideDisc
open PlanarFieldEquations

theorem quarterComplexGradient_const (e : Frame) (f₀ : ℝ) : quarterComplexGradient e (fun _ => f₀) = fun _ => 0 := by
  funext y
  have h : covariantDeriv e (0 : Connection ℝ) (fun _ => f₀) y = 0 := by
    ext i; simp [covariantDeriv, covariantDerivAlong, Frame.directionalDeriv]
  simp [quarterComplexGradient, Frame.scaledComplexGradient, h, complexStructure]

def halfTanhVector (z : ℂ) : RealFourSpace := WithLp.toLp 2 ![0, Real.tanh z.re / 2, 0, Real.tanh z.im / 2]

theorem halfTanhVector_eq : halfTanhVector = fun w => (Real.tanh w.re / 2) • (EuclideanSpace.single 1 1 : RealFourSpace) +
    (Real.tanh w.im / 2) • (EuclideanSpace.single 3 1 : RealFourSpace) := by
  funext w; ext i; fin_cases i <;> simp [halfTanhVector]

theorem hasDerivAt_half_tanh_smul (r : ℝ) (v : RealFourSpace) : HasDerivAt (fun r => (Real.tanh r / 2) • v) (((1 - Real.tanh r ^ 2) / 2) • v) r :=
  ((HyperbolicProductSeedField.hasDerivAt_tanh r).div_const 2).smul_const v

theorem derivAlong_halfTanhVector (z : ℂ) : derivAlongReal halfTanhVector z = ((1 - Real.tanh z.re ^ 2) / 2) • (EuclideanSpace.single 1 1 : RealFourSpace) ∧
    derivAlongImag halfTanhVector z = ((1 - Real.tanh z.im ^ 2) / 2) • (EuclideanSpace.single 3 1 : RealFourSpace) :=
  HyperbolicProductSeedField.derivAlong_of_eq_add_re_im (hasDerivAt_half_tanh_smul _ _) (hasDerivAt_half_tanh_smul _ _) halfTanhVector halfTanhVector_eq

theorem differentiableAt_halfTanhVector (z : ℂ) : DifferentiableAt ℝ halfTanhVector z := by
  rw [halfTanhVector_eq]
  exact ((hasDerivAt_half_tanh_smul _ _).differentiableAt.comp z Complex.reCLM.differentiableAt).add
    ((hasDerivAt_half_tanh_smul _ _).differentiableAt.comp z Complex.imCLM.differentiableAt)

variable [Fact WarpedFrameFormulas] [Fact InterpolatedMetricFamilyProperties] {x : RealFourSpace}

theorem connectionFormICoeff_add_quarterComplexGradient_eventuallyEq (hx : planeComplexCoord x ∈ outsideUnitDisc) (f₀ : ℝ) :
    (fun y => (warpedMetric 0).orthonormalFrame.connectionFormICoeff y + quarterComplexGradient (warpedMetric 0).orthonormalFrame (fun _ => f₀) y) =ᶠ[𝓝 x] fun y => halfTanhVector (planeComplexCoord y) := by
  have hc : Continuous planeComplexCoord := ((Fact.out : WarpedFrameFormulas) (warpedMetric 0) outsideUnitDisc warpedMetric_zero_isSmoothPositiveOn).2.2.1.continuous
  filter_upwards [(isOpen_outsideUnitDisc.preimage hc).mem_nhds hx] with y hy
  rw [quarterComplexGradient_const, connectionFormICoeff_warpedMetric_zero_eq hy, add_zero]; rfl

theorem covariantDeriv_congr {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W)
    {u v : RealFourSpace → W} {y : RealFourSpace} (h : u =ᶠ[𝓝 y] v) : covariantDeriv e Γ u y = covariantDeriv e Γ v y := by
  unfold covariantDeriv covariantDerivAlong Frame.directionalDeriv
  congr 1; funext i; rw [h.fderiv_eq, h.self_of_nhds]

theorem quarterTwistSelfDualCurvature_eq_unitSelfDualI (hx : planeComplexCoord x ∈ outsideUnitDisc) (f₀ : ℝ) : quarterTwistSelfDualCurvature (warpedMetric 0).orthonormalFrame (fun _ => f₀) x = unitSelfDualI := by
  have hd : ∀ i, (warpedMetric 0).orthonormalFrame.directionalDeriv i (fun y => (warpedMetric 0).orthonormalFrame.connectionFormICoeff y + quarterComplexGradient (warpedMetric 0).orthonormalFrame (fun _ => f₀) y) x =
      (warpedMetric 0).orthonormalFrame.directionalDeriv i (fun y => halfTanhVector (planeComplexCoord y)) x := fun i => by
    unfold Frame.directionalDeriv; rw [(connectionFormICoeff_add_quarterComplexGradient_eventuallyEq hx f₀).fderiv_eq]
  obtain ⟨d0, d1, d2, d3⟩ := directionalDeriv_warpedMetric_zero_comp_complexCoord hx halfTanhVector (differentiableAt_halfTanhVector _)
  rw [(derivAlong_halfTanhVector _).1] at d0
  rw [(derivAlong_halfTanhVector _).2] at d2
  have hu : (warpedMetric 0).orthonormalFrame.connectionFormICoeff x + quarterComplexGradient (warpedMetric 0).orthonormalFrame (fun _ => f₀) x = halfTanhVector (planeComplexCoord x) := (connectionFormICoeff_add_quarterComplexGradient_eventuallyEq hx f₀).self_of_nhds
  unfold quarterTwistSelfDualCurvature Frame.twistSelfDualCurvature
  rw [covariantDeriv_congr _ _ (connectionFormICoeff_add_quarterComplexGradient_eventuallyEq hx f₀)]
  ext a
  fin_cases a
  all_goals simp [selfDualComponents, antisymmetrize, cotangentTensorEntry, covariantDeriv, covariantDerivAlong, d0, d1, d2, d3, Connection.cotangentTensor, connectionCoeff_warpedMetric_zero_eq hx, Fin.sum_univ_four]
  all_goals simp [halfTanhVector, unitSelfDualI]
  all_goals ring

end WarpedMetricOutsideDisc
end MonopoleEquations
