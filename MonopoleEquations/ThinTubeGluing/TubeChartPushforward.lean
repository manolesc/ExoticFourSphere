import MonopoleEquations.ThinTubeGluing.SmoothConfigurationPullback
import MonopoleEquations.ConnectionsAndCurvature.TwoFormDecomposition
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions CoveringPushforward

theorem tubeChartPushforwardExists_of_properties [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact TubeChartPullbackOperatorProperties] [Fact CoverCoordinateDeckProperties] [Fact RightHandSideProperties] [Fact OrthonormalFrameIsTubeBackground]
    [Fact FrameChangeActionProperties] [Fact FieldEquationTransitionCovariance] : TubeChartPushforwardExists := by
  intro X _ _ _ _ _ _ _ 𝒜 B M Ω L ρ T hB
  exact ⟨fun c' hsm hc => exists_smoothConfiguration_pullback_eq T hB c' hsm hc,
    fun Y Y' c c' hY hY' hU hc hc' hag => ⟨_, piecewiseConfig_isSmoothConfiguration_and_eq M hY hY' hU hc hc' hag⟩,
    fun g' ρ' hρ hg => exists_isGaugeTransformation_pullbackGauge_eq T hB g' ρ' hρ hg,
    fun R₁ R₂ Nz h1 h2 hN => exists_pointwisePerturbation_pullback_eq T hB R₁ R₂ Nz h1 h2 hN⟩

instance instFactTubeChartPushforwardExists
    [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartRadiusProperties] [Fact TubeChartPullbackOperatorProperties] [Fact CoverCoordinateDeckProperties] [Fact RightHandSideProperties] [Fact OrthonormalFrameIsTubeBackground]
    [Fact FrameChangeActionProperties] [Fact FieldEquationTransitionCovariance] : Fact TubeChartPushforwardExists := ⟨tubeChartPushforwardExists_of_properties⟩

end MonopoleEquations
