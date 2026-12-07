import MonopoleEquations.BubbleTreeModels.RotateAndReframeDeformationKernel
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open RotateAndReframe

theorem rotateAndReframeInvariance_holds [Fact LeftRightMulIsDoubleCover] [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant]
    [Fact ConstantCurvatureModels] [Fact LocalIsometryNaturality] [Fact SegmentParallelTransportProperties] [Fact TwoChartConnectionProperties] [Fact NaturalUnderLocalIsometry] [Fact PrincipalSymbolEquivariance] :
    RotateAndReframeInvariance := by
  intro r s v h c hv hh hc
  refine ⟨rotateAndReframe_isSmoothAntiSelfDual hv hh hc, energyDensity_rotateAndReframe hv hh c, mass_rotateAndReframe hv hh c, isCentred_rotateAndReframe hv hh c,
    deformationKernelDim_rotateAndReframe hv hh c, fun Y θ hθ => framingAtInfinity_rotateAndReframe hv hh c Y θ hθ, fun y hy => frameField_rotateAndReframe_one hv hh hy, ?_⟩
  intro V _ _ P hP ψ
  exact mem_chiralAdjointL2Kernel_rotateAndReframe_iff hP hv hh c ψ

instance instFactRotateAndReframeInvariance
    [Fact LeftRightMulIsDoubleCover] [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] [Fact FieldStrengthPullbackNaturality] [Fact CurvatureGaugeCovariant]
    [Fact ConstantCurvatureModels] [Fact LocalIsometryNaturality] [Fact SegmentParallelTransportProperties] [Fact TwoChartConnectionProperties] [Fact NaturalUnderLocalIsometry] [Fact PrincipalSymbolEquivariance] :
    Fact RotateAndReframeInvariance := ⟨rotateAndReframeInvariance_holds⟩

end MonopoleEquations
