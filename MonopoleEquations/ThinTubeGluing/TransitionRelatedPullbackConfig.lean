import MonopoleEquations.ThinTubeGluing.GaugeTransformConjugation
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.TransitionSymmetryActions
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem isOpen_chartTargetOver {Y : Set X} (hY : IsOpen Y) (a : Fin 𝒜.numCharts) : IsOpen (𝒜.chartTargetOver Y a) :=
  (𝒜.chart a).isOpen_inter_preimage_symm hY

theorem contDiffOn_toFields {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜} (c : Configuration 𝒜 2 2 RepresentationSpace) (a : Fin 𝒜.numCharts) {S : Set RealFourSpace}
    (hA : ContDiffOn ℝ ∞ (c.potential a) S) (hΦ : ContDiffOn ℝ ∞ (c.matterField a) S) : ContDiffOn ℝ ∞ (c.toFields a) S :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).symm.contDiff.comp_contDiffOn (hA.prodMk hΦ)
end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

theorem isTransition_inter_preimage_of_diagonalLift [Fact TubeChartPullbackViaAnyLift] (hD : B.HasDiagonalTransitions) {b W k} (hL : T.DiagonalLift b W k) {Y : Set X} (hY : IsOpen Y) :
    IsOpen (W ∩ T.coveringMap ⁻¹' Y) ∧ W ∩ T.coveringMap ⁻¹' Y ⊆ tube ρ ∩ T.coveringMap ⁻¹' Y ∧
    IsTransition branchedCoverMetric.orthonormalFrame (W ∩ T.coveringMap ⁻¹' Y) (M.frame b) (𝒜.chartTargetOver Y b) (𝒜.chart b ∘ T.coveringMap) k := by
  have hW := isOpen_of_diagonalLift T hD hL
  have hWT : W ⊆ tube ρ := fun y hy => (hL.subset hy).1
  have ho : IsOpen (W ∩ T.coveringMap ⁻¹' Y) := (T.continuousOn_coveringMap.mono hWT).isOpen_inter_preimage hW hY
  refine ⟨ho, fun y hy => ⟨hWT hy.1, hy.2⟩, isTransition_restrict hL.transition ho inter_subset_left (isOpen_chartTargetOver hY b)
    inter_subset_left fun y hy => ⟨hL.transition.isLocalIsometry.mapsTo hy.1, ?_⟩⟩
  simp only [mem_preimage, Function.comp_apply, (𝒜.chart b).left_inv (hL.subset hy.1).2]
  exact hy.2

theorem fieldsRelatedByTransition_pullbackConfig_of_diagonalLift [Fact TubeChartPullbackViaAnyLift] (hD : B.HasDiagonalTransitions) {b W k} (hL : T.DiagonalLift b W k) {Y : Set X} (hY : IsOpen Y)
    {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsSmoothConfigurationOn Y c) :
    FieldsRelatedByTransition branchedCoverMetric.orthonormalFrame (W ∩ T.coveringMap ⁻¹' Y) (M.frame b) (𝒜.chartTargetOver Y b) (𝒜.chart b ∘ T.coveringMap) k (T.pullbackConfig c) (c.toFields b) := by
  obtain ⟨-, -, htr⟩ := isTransition_inter_preimage_of_diagonalLift T hD hL hY
  have hS := ((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 b W k hL
  refine ⟨htr, contDiffOn_toFields (B := B) c b (hc.contDiffOn_potential b) (hc.contDiffOn_matterField b), fun y hy => ?_, fun y hy => ?_⟩
  · have := (hS.2 y hy.1 Y hY hy.2).1 c hc
    simp only [potentialPart, this]; rfl
  · have := (hS.2 y hy.1 Y hY hy.2).1 c hc
    simp only [spinorPart, this]; rfl

end
end MonopoleEquations.TransitionSymmetryActions
