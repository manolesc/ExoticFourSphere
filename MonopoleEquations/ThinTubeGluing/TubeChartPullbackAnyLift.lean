import MonopoleEquations.ThinTubeGluing.PullbackGaugeConjugation
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions PullbackDiagonalLift

theorem tubeChartPullbackViaAnyLift [Fact ExistsOrbitTubularNeighborhood] : TubeChartPullbackViaAnyLift := by
  intro X _ _ _ _ _ _ _ 𝒜 B M Ω L ρ T hB
  refine ⟨fun b x hx => exists_diagonalLift T b hx, fun b W k hL => ⟨isOpen_of_diagonalLift T hL, fun x hx Y _ hY => ?_⟩⟩
  exact ⟨fun c hc => pullbackConfig_eq_of_diagonalLift T hB hL hx hY c hc, fun v hv => pullbackFieldFamily_eq_of_diagonalLift T hB hL hx hY v hv,
    fun w hw => pullbackEquationFamily_eq_of_diagonalLift T hB hL hx hY w hw, fun ξ hξ => pullbackGaugeAlgebraFamily_eq_of_diagonalLift T hB hL hx hY ξ hξ,
    fun g hg => pullbackGauge_eq_conj T hB hL hx g hg, fun N hN v => pullbackPerturbation_positiveAction T hB hL hx N hN v,
    fun hs _ => normalizesImagI_and_framedDistSeedOrbit_eq_of_one_lt T hB hL hx hs⟩

instance instFactTubeChartPullbackViaAnyLift [Fact ExistsOrbitTubularNeighborhood] : Fact TubeChartPullbackViaAnyLift := ⟨tubeChartPullbackViaAnyLift⟩

end MonopoleEquations
