import MonopoleEquations.BubbleTreeModels.StabilizedMomentFunctional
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

lemma continuousOn_momentFunctional_ofStabilizedConfiguration [Fact TendstoMoments] [Fact TendstoTreeOfConvergesWithoutBubbles] (hS : StandingHypotheses 𝒟) (p : ThickeningChoice 𝒜 r s V) {b ε ε₀ : ℝ}
    (hε₀ : 0 < ε₀) {k : ℕ} {Y : Type} [TopologicalSpace Y] (K : FibredBundleSection k Y) (z : K.chartIndexType → Y → StabilizedConfiguration 𝒜 r s V p.numWords)
    (χ : K.chartIndexType → Y → Fin k → ThickenedTargetSpace 𝒜 V p.numWords) (hK : IsFibredBundleSectionLift hB 𝒟 p b ε K z χ) (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s)
    (α : MomentFunctionalIndex 𝒜 r s V p.numWords) (i : K.chartIndexType) :
    ContinuousOn (fun y => (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z i y) (χ i y)).momentFunctional 𝒟.metric C H ε₀ α) (K.chart i).source := by
  intro y hy
  rw [ContinuousWithinAt, tendsto_iff_ultrafilter]
  intro U hU
  let z' : Y → StabilizedConfiguration 𝒜 r s V p.numWords := fun y' => ⟨K.time y', (z i y').configuration, (z i y').spinorParameter, (z i y').curvatureParameter⟩
  have hz' : ∀ y' ∈ (K.chart i).source, z' y' = z i y' := fun y' hy' => by
    have ht := (hK.memThickenedRegion i y' hy').2.1
    show (⟨K.time y', (z i y').configuration, (z i y').spinorParameter, (z i y').curvatureParameter⟩ : StabilizedConfiguration 𝒜 r s V p.numWords) = z i y'
    rw [← ht]
  have hsrc : ∀ᶠ y' in (U : Filter Y), y' ∈ (K.chart i).source := hU self_mem_nhdsWithin
  have hreg : ∀ y' ∈ (K.chart i).source, MemThickenedRegion 𝒟 p b ε ⟨B, hB⟩ (z' y') ∧
      p.IsOrthonormalSolutionBasis (𝒟.metric (z' y').time) (z' y').configuration (χ i y') := fun y' hy' => by
    obtain ⟨h1, -, h3, -, -⟩ := hK.memThickenedRegion i y' hy'
    rw [hz' y' hy'] at *
    exact ⟨h1, by rw [(hK.memThickenedRegion i y' hy').2.1]; exact h3⟩
  obtain ⟨hRc, hχc⟩ := hK.continuousWithinAt i y hy
  have hall : TendstoBubbleTreeInAllCharts (P := P) (U : Filter Y) hB 𝒟 p ε₀ z' (χ i) (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z' y) (χ i y))
      ∅ (fun _ _ _ => 1) (fun _ _ => 0) (fun v => Fin.elim0 v) (fun _ v => Fin.elim0 v)
      (fun _ v => Fin.elim0 v) (fun _ v => Fin.elim0 v) := by
    refine ⟨hε₀, ofStabilizedConfiguration_isAdmissible hB 𝒟 p _ _ (hreg y hy).1 (hreg y hy).2, ?_, ⟨b + 1, ?_⟩,
      fun a => ⟨fun v => Fin.elim0 v, fun v => Fin.elim0 v⟩, fun a => ?_⟩
    · filter_upwards [hsrc] with y' hy'
      exact ofStabilizedConfiguration_isAdmissible hB 𝒟 p _ _ (hreg y' hy').1 (hreg y' hy').2
    · filter_upwards [hsrc] with y' hy'
      exact (hreg y' hy').1.matterFieldNormLt
    · refine (@Fact.out TendstoTreeOfConvergesWithoutBubbles _) r s V X P 𝒜 B hB 𝒟 hS p k Y U z' (χ i) (z' y) (χ i y) ?_
        (tendstoModGaugeOffFinite_mono hU hRc) (fun c => ⟨tendstoSectionsModGauge_mono hU (hχc c).1, ((hχc c).2).tendsto.mono_left hU⟩) _
      filter_upwards [hsrc] with y' hy'
      exact (hreg y' hy').1.isSolution.isSmoothConfiguration
  have hmc := (@Fact.out TendstoMoments _) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C Y U z' (χ i)
    (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z' y) (χ i y)) ∅ (fun _ _ _ => 1) (fun _ _ => 0) (fun v => Fin.elim0 v)
    (fun _ v => Fin.elim0 v) (fun _ v => Fin.elim0 v) (fun _ v => Fin.elim0 v) hall H α
  rw [← hz' y hy]
  refine hmc.congr' ?_
  filter_upwards [hsrc] with y' hy'
  rw [hz' y' hy']

end ModuliLimitConvergence
end MonopoleEquations
