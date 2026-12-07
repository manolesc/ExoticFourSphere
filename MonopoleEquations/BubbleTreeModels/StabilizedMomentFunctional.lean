import MonopoleEquations.BubbleTreeModels.ModuliConvergenceMonotonicity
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

lemma momentFunctional_ofStabilizedConfiguration_eq_act [Fact MomentFunctionalIsoInvariance] [Fact MomentFunctionalEquivariance] (hS : StandingHypotheses 𝒟) (p : ThickeningChoice 𝒜 r s V) {b ε ε₀ : ℝ}
    (hε₀ : 0 < ε₀) {k : ℕ} {Y : Type} [TopologicalSpace Y] (K : FibredBundleSection k Y) (z : K.chartIndexType → Y → StabilizedConfiguration 𝒜 r s V p.numWords)
    (χ : K.chartIndexType → Y → Fin k → ThickenedTargetSpace 𝒜 V p.numWords) (hK : IsFibredBundleSectionLift hB 𝒟 p b ε K z χ) (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s)
    (α : MomentFunctionalIndex 𝒜 r s V p.numWords) (i j : K.chartIndexType) (y : Y) (hy : y ∈ (K.chart i).source ∩ (K.chart j).source) :
    (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z i y) (χ i y)).momentFunctional 𝒟.metric C H ε₀ α =
      MomentSpaceUpToOrder.act (K.transition i j y) ((BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z j y) (χ j y)).momentFunctional 𝒟.metric C H ε₀ α) := by
  obtain ⟨hRi, hti, hFi, -, -⟩ := hK.memThickenedRegion i y hy.1
  obtain ⟨hRj, htj, hFj, -, -⟩ := hK.memThickenedRegion j y hy.2
  obtain ⟨h, hg, hz, hχ⟩ := hK.gaugeEquivalent_on_overlap i j y hy
  have hT : (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z i y) (χ i y)).IsAdmissible 𝒟 ε₀ :=
    ofStabilizedConfiguration_isAdmissible hB 𝒟 p _ _ hRi (by rw [hti]; exact hFi)
  have hT₀ : (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z j y) (χ j y)).IsAdmissible 𝒟 ε₀ :=
    ofStabilizedConfiguration_isAdmissible hB 𝒟 p _ _ hRj (by rw [htj]; exact hFj)
  have hu : K.transition i j y ∈ unitary (StandardInnerSpaceEnd k) := K.transition_mem_unitary i j y hy
  obtain ⟨hadm', -, hmom, -⟩ := (@Fact.out MomentFunctionalEquivariance _) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C H hε₀
    (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z j y) (χ j y)) hT₀ (K.transition i j y) hu
  have hiso : BubbleTree.IsIsomorphism 𝒟.metric (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z i y) (χ i y))
      ((BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z j y) (χ j y)).changeFrame (K.transition i j y)) (Equiv.refl _) h
      (fun v => Fin.elim0 v) (fun v => Fin.elim0 v) :=
    ⟨⟨fun a => ⟨hg.smooth a, hg.mem_unitary a⟩, hg.mul_gaugePart_eq⟩, hz, fun v => Fin.elim0 v, fun v => Fin.elim0 v,
      fun v => Fin.elim0 v, fun c => Fin.elim0 c, fun v => Fin.elim0 v, fun v => Fin.elim0 v⟩
  have hfr : BubbleTree.FramesCorrespond (P := P) (BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z i y) (χ i y))
      ((BubbleTree.ofStabilizedConfiguration ⟨B, hB⟩ (z j y) (χ j y)).changeFrame (K.transition i j y)) (Equiv.refl _) h
      (fun v => Fin.elim0 v) (fun v => Fin.elim0 v) := by
    intro a
    refine ⟨?_, (hχ a).2, fun v => Fin.elim0 v⟩
    have := gaugeTransform_sum_smul_fst (P := P) h (fun c => (K.transition i j y).entry a c) (χ j y)
    intro b x hx
    show (χ i y a).1 b x = (ThickenedTargetSpace.gaugeTransform P h (∑ c, (K.transition i j y).entry a c • χ j y c)).1 b x
    rw [(hχ a).1 b hx]
    exact (congrFun (congrFun this b) x).symm
  have hinv := ((@Fact.out MomentFunctionalIsoInvariance _) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C H hε₀ _ _ _ _ _ _ hT hadm'
    hiso hfr).2 α
  rw [hinv, hmom]

end ModuliLimitConvergence
end MonopoleEquations
