import MonopoleEquations.ThinTubeGluing.ConfigurationCocycleOverlap
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.TransitionSymmetryActions
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

theorem contDiffOn_infinitesimalGaugeAction [Fact DeformationOperatorCalculus] {Y : Set X} (hY : IsOpen Y) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsSmoothConfigurationOn Y c)
    (a : Fin 𝒜.numCharts) {ξ' : RealFourSpace → GaugeAlgebra} (hξ : ContDiffOn ℝ ∞ ξ' (𝒜.chartTargetOver Y a)) :
    ContDiffOn ℝ ∞ (infinitesimalGaugeAction (M.frame a) (c.toFields a) ξ') (𝒜.chartTargetOver Y a) :=
  ((Fact.out : DeformationOperatorCalculus).2 (M.frame a) (𝒜.chartTargetOver Y a) 0 (c.toFields a)
    (isSmoothOn_mono (M.frame_isSmoothOn a) (isOpen_chartTargetOver hY a) inter_subset_left)
    ((contDiffOn_const (c := (0 : EquationSpace))).congr fun _ _ => rfl)
    (contDiffOn_toFields (B := B) c a (hc.contDiffOn_potential a) (hc.contDiffOn_matterField a)) (fun _ _ _ _ _ => (map_zero _).symm)).2.2.2.2.1 ξ' hξ |>.1

theorem differentiableAt_of_isEquivariantPointwisePerturbation {N : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} (hN : IsEquivariantPointwisePerturbation B fun _ => N) (b : Fin 𝒜.numCharts) {y : RealFourSpace} (hy : y ∈ 𝒜.chartTarget b)
    (w : MatterSpace) : DifferentiableAt ℝ (N b y) w := by
  have hO : IsOpen ((univ : Set ℝ) ×ˢ 𝒜.chartTarget b ×ˢ (univ : Set MatterSpace)) :=
    isOpen_univ.prod ((𝒜.chart b).open_target.prod isOpen_univ)
  have hF := (hN.isSmoothFibreMapFamily.contDiffOn b).differentiableOn (by simp)
  have hF' : DifferentiableAt ℝ (fun z : ℝ × RealFourSpace × MatterSpace => N b z.2.1 z.2.2) ((0 : ℝ), y, w) :=
    hF.differentiableAt (hO.mem_nhds ⟨mem_univ _, hy, mem_univ _⟩)
  have hf : DifferentiableAt ℝ (fun u : MatterSpace => ((0 : ℝ), y, u)) w :=
    (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id)
  exact (hF'.comp w hf : DifferentiableAt ℝ ((fun z : ℝ × RealFourSpace × MatterSpace => N b z.2.1 z.2.2) ∘
    fun u : MatterSpace => ((0 : ℝ), y, u)) w)

variable [Fact CoverCoordinateDeckProperties] [Fact TransitionGroupoidLaws] [Fact TubeChartPullbackViaAnyLift] [Fact OrthonormalFrameIsTubeBackground] [Fact FrameChangeActionProperties]

theorem pullbackField_infinitesimalGaugeAction [Fact DeformationOperatorCalculus] (hD : B.HasDiagonalTransitions) {Y : Set X} (hY : IsOpen Y) {c : Configuration 𝒜 2 2 RepresentationSpace}
    (hc : M.IsSmoothConfigurationOn Y c) {ξ} (hξ : B.adjointCocycle.IsSmoothSectionOn Y ξ) :
    B.configCocycle.IsSmoothSectionOn Y (fun a => infinitesimalGaugeAction (M.frame a) (c.toFields a) (ξ a)) ∧
      EqOn (T.pullbackField fun a => infinitesimalGaugeAction (M.frame a) (c.toFields a) (ξ a)) (infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame (T.pullbackConfig c) (T.pullbackGaugeAlgebra ξ)) (tube ρ ∩ T.coveringMap ⁻¹' Y) := by
  refine ⟨⟨fun a => contDiffOn_infinitesimalGaugeAction hY hc a (hξ.1 a), fun a b y hy => ?_⟩, fun x hx => ?_⟩
  · rw [configCocycle_apply]
    exact infinitesimalGaugeAction_eq_of_related (fieldsRelatedByTransition_toFields_overlap hY hc a b) (hξ.1 b) (fun y hy => hξ.2 a b y hy) hy
  · obtain ⟨W, hL, hW⟩ := exists_diagonalLift_chosenLift T hD hx.1
    have hS := ((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 _ W _ hL
    exact (infinitesimalGaugeAction_eq_of_related (fieldsRelatedByTransition_pullbackConfig_of_diagonalLift T hD hL hY hc) (hξ.1 _)
      (fun y hy => (hS.2 y hy.1 Y hY hy.2).2.2.2.1 ξ hξ) ⟨hW, hx.2⟩).symm

theorem pullbackConfig_gaugeFixing_linearization (hD : B.HasDiagonalTransitions) {Y : Set X} (hY : IsOpen Y) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsSmoothConfigurationOn Y c) :
    ∀ v N, B.configCocycle.IsSmoothSectionOn Y v → IsEquivariantPointwisePerturbation B (fun _ => N) → ∀ x ∈ tube ρ ∩ T.coveringMap ⁻¹' Y,
      balancedGaugeCondition branchedCoverMetric.orthonormalFrame (T.pullbackConfig c) (T.pullbackField v) x = T.pullbackGaugeAlgebra (fun a => balancedGaugeCondition (M.frame a) (c.toFields a) (v a)) x ∧
      periodicLinearizedEquations branchedCoverMetric.orthonormalFrame (T.pullbackPerturbation N) (T.pullbackConfig c) (T.pullbackField v) x = T.pullbackEquation (fun a => periodicLinearizedEquations (M.frame a) (N a) (c.toFields a) (v a)) x := by
  intro v N hv hN x hx
  obtain ⟨W, hL, hW⟩ := exists_diagonalLift_chosenLift T hD hx.1
  have hS := ((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 _ W _ hL
  have R := fieldsRelatedByTransition_pullbackConfig_of_diagonalLift T hD hL hY hc
  have hvr : ∀ y ∈ W ∩ T.coveringMap ⁻¹' Y, T.pullbackField v y = fieldSymmetryAction (T.chosenLift x y) (v (T.chartIndex x) ((𝒜.chart (T.chartIndex x) ∘ T.coveringMap) y)) :=
    fun y hy => (hS.2 y hy.1 Y hY hy.2).2.1 v hv
  refine ⟨gaugeFixing_eq_of_related R (hv.1 _) hvr ⟨hW, hx.2⟩, linearizedEquations_eq_of_related R (hv.1 _) hvr ⟨hW, hx.2⟩
    (fun w => (hS.2 x hW Y hY hx.2).2.2.2.2.2.1 N hN w) (differentiableAt_of_isEquivariantPointwisePerturbation hN _ ?_ _)⟩
  exact (𝒜.chart _).map_source (coveringMap_mem_chart_chartIndex_source T x)

end
end MonopoleEquations.TransitionSymmetryActions
