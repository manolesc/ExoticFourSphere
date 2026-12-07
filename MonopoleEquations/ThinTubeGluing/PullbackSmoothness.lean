import MonopoleEquations.ThinTubeGluing.PullbackGaugeFixingLinearization
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.TransitionSymmetryActions
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

theorem contDiff_positiveAction : ContDiff ℝ ∞ (fun k : SpinGaugeMonoid 2 2 => bifundamentalDoubletFirstRep.positiveAction k) :=
  (bifundamentalDoubletFirstRep.quaternionMul.contDiff.comp contDiff_fst).mul (bifundamentalDoubletFirstRep_valid.contDiff_groupAction.comp (contDiff_snd.comp contDiff_snd))

theorem contDiff_fieldSymmetryAction [Fact FrameChangeActionProperties] : ContDiff ℝ ∞ (fieldSymmetryAction : SpinGaugeMonoid 2 2 → _) :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem contDiff_equationSymmetryAction [Fact FrameChangeActionProperties] : ContDiff ℝ ∞ (equationSymmetryAction : SpinGaugeMonoid 2 2 → _) :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem contDiffOn_gaugeComponent {U : Set RealFourSpace} {k : RealFourSpace → SpinGaugeMonoid 2 2} (h : ContDiffOn ℝ ∞ k U) :
    ContDiffOn ℝ ∞ (fun y => (k y).2.2) U :=
  (contDiff_snd.comp contDiff_snd).comp_contDiffOn h

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)
variable [Fact CoverCoordinateDeckProperties] [Fact TransitionGroupoidLaws] [Fact TubeChartPullbackViaAnyLift] [Fact OrthonormalFrameIsTubeBackground] [Fact FrameChangeActionProperties]

theorem contDiffOn_tube_of_forall_diagonalLift (hD : B.HasDiagonalTransitions) {Y : Set X} (hY : IsOpen Y) {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f : RealFourSpace → F)
    (H : ∀ x ∈ tube ρ ∩ T.coveringMap ⁻¹' Y, ∀ W, T.DiagonalLift (T.chartIndex x) W (T.chosenLift x) → x ∈ W →
      ContDiffOn ℝ ∞ f (W ∩ T.coveringMap ⁻¹' Y)) : ContDiffOn ℝ ∞ f (tube ρ ∩ T.coveringMap ⁻¹' Y) := by
  refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
  obtain ⟨W, hL, hW⟩ := exists_diagonalLift_chosenLift T hD hx.1
  obtain ⟨ho, -, -⟩ := isTransition_inter_preimage_of_diagonalLift T hD hL hY
  exact ⟨_, ho, ⟨hW, hx.2⟩, (H x hx W hL hW).mono inter_subset_right⟩

theorem contDiffOn_pullbackField (hD : B.HasDiagonalTransitions) {Y : Set X} (hY : IsOpen Y) {v} (hv : B.configCocycle.IsSmoothSectionOn Y v) :
    ContDiffOn ℝ ∞ (T.pullbackField v) (tube ρ ∩ T.coveringMap ⁻¹' Y) := by
  refine contDiffOn_tube_of_forall_diagonalLift T hD hY _ fun x hx W hL hW => ?_
  obtain ⟨-, -, htr⟩ := isTransition_inter_preimage_of_diagonalLift T hD hL hY
  have hS := ((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 _ W _ hL
  refine ((contDiff_fieldSymmetryAction.comp_contDiffOn htr.contDiffOn).clm_apply
    ((hv.1 _).comp htr.isLocalIsometry.contDiffOn htr.isLocalIsometry.mapsTo)).congr fun y hy => ?_
  exact (hS.2 y hy.1 Y hY hy.2).2.1 v hv

theorem contDiffOn_pullbackGaugeAlgebra (hD : B.HasDiagonalTransitions) {Y : Set X} (hY : IsOpen Y) {ξ} (hξ : B.adjointCocycle.IsSmoothSectionOn Y ξ) :
    ContDiffOn ℝ ∞ (T.pullbackGaugeAlgebra ξ) (tube ρ ∩ T.coveringMap ⁻¹' Y) := by
  refine contDiffOn_tube_of_forall_diagonalLift T hD hY _ fun x hx W hL hW => ?_
  obtain ⟨-, -, htr⟩ := isTransition_inter_preimage_of_diagonalLift T hD hL hY
  have hS := ((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 _ W _ hL
  refine ((InfinitesimalGaugeAlgebra.contDiff_adjointAction.comp_contDiffOn (contDiffOn_gaugeComponent htr.contDiffOn)).clm_apply
    ((hξ.1 _).comp htr.isLocalIsometry.contDiffOn htr.isLocalIsometry.mapsTo)).congr fun y hy => ?_
  exact (hS.2 y hy.1 Y hY hy.2).2.2.2.1 ξ hξ

theorem contDiffOn_pullbackConfig (hD : B.HasDiagonalTransitions) {Y : Set X} (hY : IsOpen Y) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsSmoothConfigurationOn Y c) :
    ContDiffOn ℝ ∞ (T.pullbackConfig c) (tube ρ ∩ T.coveringMap ⁻¹' Y) := by
  refine contDiffOn_tube_of_forall_diagonalLift T hD hY _ fun x hx W hL hW => ?_
  obtain ⟨-, -, htr⟩ := isTransition_inter_preimage_of_diagonalLift T hD hL hY
  have hS := ((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 _ W _ hL
  have hA := (Fact.out : ConnectionTransitionCovariance).contDiffOn_transitionPotential htr (hc.contDiffOn_potential _)
  have hΦ := (contDiff_positiveAction.comp_contDiffOn htr.contDiffOn).clm_apply
    ((hc.contDiffOn_matterField _).comp htr.isLocalIsometry.contDiffOn htr.isLocalIsometry.mapsTo)
  refine ((WithLp.prodContinuousLinearEquiv 2 ℝ (CotangentTensor GaugeAlgebra) MatterSpace).symm.contDiff.comp_contDiffOn
    (hA.prodMk hΦ)).congr fun y hy => ?_
  exact (hS.2 y hy.1 Y hY hy.2).1 c hc

theorem isSmoothUnitaryOn_pullbackGauge (hD : B.HasDiagonalTransitions) {g} (hg : B.IsGaugeTransformation g) : IsSmoothUnitaryOn (T.pullbackGauge g) (tube ρ) := by
  have hTT : tube ρ ∩ T.coveringMap ⁻¹' univ = tube ρ := by simp
  refine ⟨?_, fun x hx => ?_⟩
  · rw [← hTT]
    refine contDiffOn_tube_of_forall_diagonalLift T hD isOpen_univ _ fun x hx W hL hW => ?_
    obtain ⟨-, -, htr⟩ := isTransition_inter_preimage_of_diagonalLift T hD hL isOpen_univ
    have hS := ((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 _ W _ hL
    have h3 := contDiffOn_gaugeComponent htr.contDiffOn
    refine ((h3.mul ((hg.smooth _).comp htr.isLocalIsometry.contDiffOn fun y hy => (htr.isLocalIsometry.mapsTo hy).1)).mul
      (contDiff_star.comp_contDiffOn h3)).congr fun y hy => ?_
    exact (hS.2 y hy.1 univ isOpen_univ trivial).2.2.2.2.1 g hg
  · have h3 := ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary bifundamentalDoubletFirstRep_valid (chosenLift_self_mem_unitary T hD hx)).2.2.2.2.2.1
    have hgu := hg.mem_unitary (T.chartIndex x) (T.chartCoord x) ((𝒜.chart _).map_source (coveringMap_mem_chart_chartIndex_source T x))
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ h3 hgu) (Unitary.star_mem h3)

end
end MonopoleEquations.TransitionSymmetryActions
