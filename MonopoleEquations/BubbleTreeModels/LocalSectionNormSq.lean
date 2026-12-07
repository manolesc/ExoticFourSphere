import MonopoleEquations.BubbleTreeModels.StabilizedMomentFunctionalContinuity
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ModuliLimitConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
variable [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {B : LiftedPrincipalBundle P 𝒜} (hB : GaugeEquivalentOffFinite B B)
  (𝒟 : DeformationPath B)
include hB

lemma normSq_eq_norm_localSection_sq [Fact ThickeningSpaceGaugeNaturality] [Fact IntegralOfCompatibleFamily] [Fact HasSmoothSectionCalculus] [Fact HasAssociatedBundleCocycles] (hS : StandingHypotheses 𝒟) (p : ThickeningChoice 𝒜 r s V)
    {b ε : ℝ} (hp : p.IsAdmissible B) {k : ℕ} {Y : Type} [TopologicalSpace Y] (K : FibredBundleSection k Y)
    (z : K.chartIndexType → Y → StabilizedConfiguration 𝒜 r s V p.numWords) (χ : K.chartIndexType → Y → Fin k → ThickenedTargetSpace 𝒜 V p.numWords) (hK : IsFibredBundleSectionLift hB 𝒟 p b ε K z χ)
    (i : K.chartIndexType) (y : Y) (hy : y ∈ (K.chart i).source) : (z i y).normSq 𝒟.metric = ‖K.localSection i y‖ ^ 2 := by
  obtain ⟨hR, ht, hF, -, hs⟩ := hK.memThickenedRegion i y hy
  have hxi := (stabilizedSection_mem_thickeningSpace hB 𝒟 hS p hp ⟨B, hB⟩ (z i y) hR.isSolution).1
  rw [ht] at hxi
  rw [norm_sq_eq_sum_sq_apply]
  simp only [hs]
  unfold StabilizedConfiguration.normSq
  rw [ht]
  exact spinorParameterInner_self_eq_sum_sq hS.isAdmissible p (𝒟.metric (K.time y)) (z i y).configuration (χ i y) hF _ hxi

end ModuliLimitConvergence
end MonopoleEquations
