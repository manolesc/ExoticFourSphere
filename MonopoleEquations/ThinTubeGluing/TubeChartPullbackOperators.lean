import MonopoleEquations.ThinTubeGluing.SymmetryActionPerturbationPullback
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions TransitionSymmetryActions

theorem tubeChartPullbackOperatorProperties_holds [Fact TubeChartPullbackViaAnyLift] [Fact CoverCoordinateDeckProperties] [Fact OrthonormalFrameIsTubeBackground] [Fact DeformationOperatorCalculus] [Fact FrameChangeActionProperties] : TubeChartPullbackOperatorProperties := by
  intro X _ _ _ _ _ _ _ 𝒜 B M Ω L ρ T hD
  refine ⟨screwMotionLift_mem_unitary, fun N hN => isTubeBackground_pullbackPerturbation T hD hN, fun N N' t => pullbackPerturbation_smul_add T N N' t,
    fun g hg => ⟨isSmoothUnitaryOn_pullbackGauge T hD hg, fun x hx => pullbackGauge_screwMotion_translation T hD hg hx⟩, fun Y hY => ?_,
    fun c N hN hc => isPerturbedSolution_iff_and_solvesOn_pullbackConfig T hD c N hN hc⟩
  refine ⟨T.continuousOn_coveringMap.isOpen_inter_preimage (isOpen_tube ρ) hY,
    fun v hv => ⟨contDiffOn_pullbackField T hD hY hv, fun x hx => pullbackField_screwMotion_translation_norm T hD hY hv hx⟩,
    fun ξ hξ => ⟨contDiffOn_pullbackGaugeAlgebra T hD hY hξ, fun x hx => pullbackGaugeAlgebra_screwMotion_translation T hD hY hξ hx⟩,
    fun c hc => ⟨contDiffOn_pullbackConfig T hD hY hc, fun x hx => pullbackConfig_screwMotion_translation_globalize T hD hY hc hx,
      fun g hg x hx => pullbackConfig_gauge_apply T hD hg c hx.1, fun c' hc' => pullbackField_toFields_sub T hD hY hc hc',
      fun ξ hξ => pullbackField_infinitesimalGaugeAction T hD hY hc hξ, pullbackConfig_gaugeFixing_linearization T hD hY hc⟩⟩

instance instFactTubeChartPullbackOperatorProperties
    [Fact TubeChartPullbackViaAnyLift] [Fact CoverCoordinateDeckProperties] [Fact OrthonormalFrameIsTubeBackground] [Fact DeformationOperatorCalculus] [Fact FrameChangeActionProperties] : Fact TubeChartPullbackOperatorProperties :=
  ⟨tubeChartPullbackOperatorProperties_holds⟩

end MonopoleEquations
