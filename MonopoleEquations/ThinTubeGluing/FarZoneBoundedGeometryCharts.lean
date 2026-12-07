import MonopoleEquations.ThinTubeGluing.PulledChartIntegralBound
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions BranchedChartPullback

theorem farZoneBoundedGeometryCharts [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] [Fact RightHandSideProperties] : FarZoneBoundedGeometryCharts := by
  intro K
  refine ⟨max K frameBoundConst, fun ρ R₁ R₂ Nz c x₀ _ hN hB hsol hbd hx hρ => ?_⟩
  refine ⟨localDataInChart x₀ c, gaugeRhsInChart x₀ Nz, spinorRhsInChart x₀ Nz, pulledChart x₀, baseCoshRe x₀, baseCoshIm x₀, rfl, localDataInChart_isPerturbedSolution hN hB hsol hbd hx hρ,
    pulledChart_zero hx, (one_le_baseCosh_and_threeHalvesRadius_le_mul x₀).1, (one_le_baseCosh_and_threeHalvesRadius_le_mul x₀).2.1, (one_le_baseCosh_and_threeHalvesRadius_le_mul x₀).2.2,
    fun y hy => ⟨distSeedOrbit_positiveAction_spinFrameChange hx hy _, covariantDeriv_sq_add_fieldStrength_sq_le_defectDensity hsol hx hρ hy⟩,
    fun u hu h0 r hr => integral_pulledChart_le_integral_slab_of_continuousOn hx hρ u hu h0 hr⟩

instance instFactFarZoneBoundedGeometryCharts [Fact CoverCoordinateDeckProperties] [Fact FrameChangeActionProperties] [Fact RightHandSideProperties] :
    Fact FarZoneBoundedGeometryCharts := ⟨farZoneBoundedGeometryCharts⟩

end MonopoleEquations
