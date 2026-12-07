import MonopoleEquations.ThinTubeGluing.SeedPotentialFarFieldBounds
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions RotatedPowerFrameChange

theorem seedCompatibleOnTube_holds [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartPullbackOperatorProperties] [Fact CoverCoordinateDeckProperties] [Fact ExactTubeSeedProperties] [Fact SeedAndUnitaryGaugeReduction] : SeedCompatibleOnTube := by
  intro δ₀ n hT X _ _ _ _ _ _ _ 𝒜 B S Ω L ρ T hok hH
  refine ⟨isSmoothConfigurationOn_seedPotential hT hok, fun x hx hs => pullbackConfig_seed_eq_toBranchedFrame hT T hok hx hs (hH x hx).1,
    fun lam x hx hl => pullbackGaugeTerm_eq_zero_of_cutoff_eq_one n T hok hH lam hx hl, fun x hx hs a ha => ?_⟩
  exact connectionFormJKPart_eq_zero_and_density_le_of_far T hok hx hs (hH x hx).1 ha

instance instFactSeedCompatibleOnTube [Fact TubeChartPullbackViaAnyLift] [Fact TubeChartPullbackOperatorProperties]
    [Fact CoverCoordinateDeckProperties] [Fact ExactTubeSeedProperties] [Fact SeedAndUnitaryGaugeReduction] : Fact SeedCompatibleOnTube :=
  ⟨seedCompatibleOnTube_holds⟩

end MonopoleEquations
