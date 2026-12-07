import MonopoleEquations.BubbleTreeModels.TreeChartFamilies
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion NNReal
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BubbleTreeCover
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

theorem vertexKind_connection_comp_dist_bounded [MeasurableSpace X] {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {b ε : ℝ} {Dt : TreeChartData B p.numWords p.extension.numConstraints}
    (hG : IsRegularCoverData 𝒟 p b ε Dt) (κ : VertexKind Dt) {d : ℕ} (A : Set (StandardInnerSpace d)) (π : StandardInnerSpace d →L[ℝ] StandardInnerSpace κ.dim)
    (hm : MapsTo π A κ.domain) :
    (∀ x ∈ A, (κ.connection (π x)).clutchingMap = κ.clutchingMap) ∧ IteratedFDerivTwoDistBoundedOnCompacts A univ (fun x => (κ.connection (π x)).potential) ∧
    IteratedFDerivTwoDistBoundedOnCompacts A univ (fun x => (κ.connection (π x)).potentialAtInfinity) ∧ (∀ m, IteratedFDerivTwoDistBoundedOnCompacts A univ fun x => κ.kernelBasis (π x) m) ∧
    HasBoundedSlopeOn A (fun x => (κ.connection (π x)).energy) := by
  rcases κ with _ | ⟨j, e, i⟩
  · exact ⟨fun _ _ => rfl, iteratedFDerivTwoDistBoundedOnCompacts_const A univ (flatBubble : TwoChartConnection r s).potential, iteratedFDerivTwoDistBoundedOnCompacts_const A univ (flatBubble : TwoChartConnection r s).potentialAtInfinity,
      fun m => Fin.elim0 m, HasBoundedSlopeOn.const A (flatBubble : TwoChartConnection r s).energy⟩
  · obtain ⟨h1, h2, h3, h4, C, h5⟩ := hG.vertex_admissible_of_mem j e i
    exact ⟨fun x hx => (h1 _ (hm hx)).2.1, iteratedFDerivTwoDistBoundedOnCompacts_comp_of_dist_le_mul h2 π.lipschitz hm, iteratedFDerivTwoDistBoundedOnCompacts_comp_of_dist_le_mul h3 π.lipschitz hm,
      fun m => iteratedFDerivTwoDistBoundedOnCompacts_comp_of_dist_le_mul (h4 m) π.lipschitz hm, HasBoundedSlopeOn.comp_of_dist_le_mul_right (f := fun x => ((Dt.bubbleCharts j e).connection i x).energy) π.lipschitz hm ⟨C, h5⟩⟩

theorem coverIndex_tree_isDistBoundedFamily [MeasurableSpace X] {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {b ε : ℝ}
    {Dt : TreeChartData B p.numWords p.extension.numConstraints} (hG : IsRegularCoverData 𝒟 p b ε Dt) {k : ℕ} (ix : CoverIndex Dt k) (ε₀ : ℝ) :
    DistControlledTreeFamily (N := p.numWords) (k := k) (admissibleParamSet 𝒟 p ε₀ ix) ((Dt.rootCharts ix.rootDim).bundle ix.rootChartIndex) ix.combinatorics.numVertices ix.combinatorics.parent ix.combinatorics.chart
      (fun v => (ix.combinatorics.vertexKind v).clutchingMap) (fun x => (Dt.rootCharts ix.rootDim).configuration ix.rootChartIndex (ix.rootParamProj x))
      (fun x v => (𝒜.chart (ix.combinatorics.chart v)).symm (ix.attachingPoint x (ix.combinatorics.rootAncestor v))) (fun x => ix.attachingPoint x)
      (fun x v => (ix.combinatorics.vertexKind v).connection (ix.vertexParamProj v x)) (fun x => ix.rootFrame x) (fun x => ix.vertexFrame x) := by
  set A := admissibleParamSet 𝒟 p ε₀ ix
  have hmζ : MapsTo ix.rootParamProj A ((Dt.rootCharts ix.rootDim).domain ix.rootChartIndex) := fun x hx => hx.1
  have hmv : ∀ v, MapsTo (ix.vertexParamProj v) A (ix.combinatorics.vertexKind v).domain := fun v x hx => hx.2.1 v
  obtain ⟨-, ⟨C, hC⟩, hR3⟩ := hG.root_regular_of_mem ix.rootDim ix.rootChartIndex
  have hR := HasBoundedSlopeOn.comp_of_dist_le_mul_right ix.rootParamProj.lipschitz hmζ ⟨C, hC⟩
  refine ⟨?_, fun a => ?_, fun v => ?_⟩
  · have ht := hR.comp_of_dist_le_mul_left LipschitzWith.prod_fst
    have hγ := hR.comp_of_dist_le_mul_left (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd)
    have hγF := hR.comp_of_dist_le_mul_left (LipschitzWith.prod_fst.comp (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd))
    have hχ : HasBoundedSlopeOn A (fun x e => (ix.rootFrame x e).2) := HasBoundedSlopeOn.pi fun e => by
      rcases h : ix.frameEquiv e with j | ⟨v, j⟩
      · simp only [CoverIndex.rootFrame, h]
        exact hR.comp_of_dist_le_mul_left (g := fun w => w.2.2.2 j) ((LipschitzWith.eval j).comp (LipschitzWith.prod_snd.comp
          (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd)))
      · simp only [CoverIndex.rootFrame, h]
        exact HasBoundedSlopeOn.const _ _
    have hatt : HasBoundedSlopeOn A (fun x v => ix.attachingPoint x v) := HasBoundedSlopeOn.pi fun v => by
      by_cases h : ix.combinatorics.attachingKind v = 0
      · simp only [CoverIndex.attachingPoint, dif_pos h]
        exact ⟨_, (coordSelection _).lipschitz.lipschitzOnWith⟩
      · simp only [CoverIndex.attachingPoint, dif_neg h]
        exact HasBoundedSlopeOn.const _ _
    have hm : HasBoundedSlopeOn A (fun x v => ((ix.combinatorics.vertexKind v).connection (ix.vertexParamProj v x)).energy) :=
      HasBoundedSlopeOn.pi fun v => (vertexKind_connection_comp_dist_bounded hG (ix.combinatorics.vertexKind v) A (ix.vertexParamProj v) (hmv v)).2.2.2.2
    exact ht.prodMk (hγ.prodMk (hγF.prodMk (hχ.prodMk (hatt.prodMk hm))))
  · obtain ⟨hA, hΦ, hχ⟩ := hR3 a
    refine ⟨iteratedFDerivTwoDistBoundedOnCompacts_comp_of_dist_le_mul hA ix.rootParamProj.lipschitz hmζ, iteratedFDerivTwoDistBoundedOnCompacts_comp_of_dist_le_mul hΦ ix.rootParamProj.lipschitz hmζ, fun e => ?_⟩
    rcases h : ix.frameEquiv e with j | ⟨v, j⟩
    · simp only [CoverIndex.rootFrame, h]
      exact iteratedFDerivTwoDistBoundedOnCompacts_comp_of_dist_le_mul (hχ j) ix.rootParamProj.lipschitz hmζ
    · simp only [CoverIndex.rootFrame, h]
      exact iteratedFDerivTwoDistBoundedOnCompacts_const A (𝒜.chartTarget a) 0
  · obtain ⟨h1, h2, h3, h4, -⟩ := vertexKind_connection_comp_dist_bounded hG (ix.combinatorics.vertexKind v) A (ix.vertexParamProj v) (hmv v)
    refine ⟨h1, h2, h3, fun e => ?_⟩
    rcases h : ix.frameEquiv e with j | ⟨v', j⟩
    · simp only [CoverIndex.vertexFrame, h]
      exact iteratedFDerivTwoDistBoundedOnCompacts_const A univ 0
    · simp only [CoverIndex.vertexFrame, h]
      by_cases hv : v' = v
      · subst hv
        simp only [if_true]
        exact (vertexKind_connection_comp_dist_bounded hG (ix.combinatorics.vertexKind v') A (ix.vertexParamProj v') (hmv v')).2.2.2.1 j
      · simp only [hv, if_false]
        exact iteratedFDerivTwoDistBoundedOnCompacts_const A univ 0

theorem exists_local_dist_le_mul_tree_section_and_moment [Fact MomentFunctionalLocallyDistControlled] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V}
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (hB : GaugeEquivalentOffFinite B B) {𝒟 : DeformationPath B} (hS : StandingHypotheses 𝒟) {p : ThickeningChoice 𝒜 r s V}
    {b ε ε₀ : ℝ} (hε₀ : 0 < ε₀) {k : ℕ} (C : ChartCutoffs 𝒜) (H : InvariantProbabilityMeasures r s) {Dt : TreeChartData B p.numWords p.extension.numConstraints}
    (hG : IsRegularCoverData 𝒟 p b ε Dt) (ix : CoverIndex Dt k) : ∀ x ∈ admissibleParamSet 𝒟 p ε₀ ix,
    (∃ L, ∃ U ∈ 𝓝[admissibleParamSet 𝒟 p ε₀ ix] x, LipschitzOnWith L (fun y => (ix.tree y).stabilizedSectionCoords 𝒟.metric) U) ∧
    ∀ α, ∃ L, ∃ U ∈ 𝓝[admissibleParamSet 𝒟 p ε₀ ix] x, LipschitzOnWith L (fun y => (ix.tree y).momentFunctional 𝒟.metric C H ε₀ α) U :=
  fun x hx => (Fact.out : MomentFunctionalLocallyDistControlled) r s V X P 𝒜 B hB 𝒟 hS p ε₀ k C H hε₀ ix.paramDim (admissibleParamSet 𝒟 p ε₀ ix) _ _ _ _ _ _ _ _
    _ _ _ (coverIndex_tree_isDistBoundedFamily hG ix ε₀) (fun y hy => hy.2.2) x hx

end BubbleTreeCover
end MonopoleEquations
