import MonopoleEquations.ThinTubeGluing.ScrewMotionTranslationPullback
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.TransitionSymmetryActions
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

theorem withLp_prod_ext {α β : Type} {x y : WithLp 2 (α × β)} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) :
    x = y := (WithLp.ext_iff 2).2 (Prod.ext h1 h2)

theorem toFields_sub_apply {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
    (c c' : Configuration 𝒜 2 2 RepresentationSpace) (a : Fin 𝒜.numCharts) (y : RealFourSpace) :
    (c'.toFields - c.toFields) a y = WithLp.toLp 2 (c'.potential a y - c.potential a y, c'.matterField a y - c.matterField a y) :=
  withLp_prod_ext (WithLp.sub_fst _ _) (WithLp.sub_snd _ _)

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)
variable [Fact CoverCoordinateDeckProperties] [Fact TransitionGroupoidLaws] [Fact TubeChartPullbackViaAnyLift] [Fact OrthonormalFrameIsTubeBackground] [Fact FrameChangeActionProperties]

theorem pullbackConfig_screwMotion_translation_globalize (hD : B.HasDiagonalTransitions) {Y : Set X} (hY : IsOpen Y) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsSmoothConfigurationOn Y c)
    {x : RealFourSpace} (hx : x ∈ tube ρ ∩ T.coveringMap ⁻¹' Y) :
    T.pullbackConfig c x = fieldSymmetryAction (rotationLift thirdTurnAngle screwMotionLift) (T.pullbackConfig c (L.screwMotion x)) ∧ T.pullbackConfig c x = T.pullbackConfig c (L.translation x) ∧
      ‖(T.pullbackConfig c x).snd‖ = 𝒜.globalize (fun a y => ‖c.matterField a y‖) (T.coveringMap x) ∧
      ‖antiSelfDualFieldStrength branchedCoverMetric.orthonormalFrame (potentialPart (T.pullbackConfig c)) x‖ = 𝒜.globalize (fun a y => ‖antiSelfDualFieldStrength (M.frame a) (c.potential a) y‖) (T.coveringMap x) ∧
      frameDefectDensity branchedCoverMetric.orthonormalFrame (T.pullbackConfig c) x = 𝒜.globalize (fun a => frameDefectDensity (M.frame a) (c.toFields a)) (T.coveringMap x) ∧
      periodicFieldEquations branchedCoverMetric.orthonormalFrame (T.pullbackConfig c) x = T.pullbackEquation (fun a => periodicFieldEquations (M.frame a) (c.toFields a)) x := by
  obtain ⟨W, hL, hW⟩ := exists_diagonalLift_chosenLift T hD hx.1
  have R := fieldsRelatedByTransition_pullbackConfig_of_diagonalLift T hD hL hY hc
  have hx1 : x ∈ W ∩ T.coveringMap ⁻¹' Y := ⟨hW, hx.2⟩
  refine ⟨pullbackConfig_eq_deckGenerator T hD 0 hY hc hx.1 hx.2, ?_, norm_positiveAction (chosenLift_self_mem_unitary T hD hx.1) _, norm_antiSelfDualFieldStrength_eq_of_related R hx1,
    defectDensity_eq_of_related R hx1, fieldEquations_eq_of_related R hx1⟩
  rw [pullbackConfig_eq_deckGenerator T hD 1 hY hc hx.1 hx.2]; exact fieldSymmetryAction_one _

theorem pullbackConfig_gauge_apply (hD : B.HasDiagonalTransitions) {g} (hg : B.IsGaugeTransformation g) (c : Configuration 𝒜 2 2 RepresentationSpace) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    T.pullbackConfig (M.applyGauge g c) x = fieldGaugeTransform branchedCoverMetric.orthonormalFrame (T.pullbackGauge g) (T.pullbackConfig c) x := by
  obtain ⟨W, hL, hW⟩ := exists_diagonalLift_chosenLift T hD hx
  have hS := ((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 _ W _ hL
  have hG : ∀ y ∈ W, T.pullbackGauge g y = (T.chosenLift x y).2.2 * g (T.chartIndex x) ((𝒜.chart (T.chartIndex x) ∘ T.coveringMap) y) *
      star (T.chosenLift x y).2.2 := fun y hy => (hS.2 y hy univ isOpen_univ (mem_univ _)).2.2.2.2.1 g hg
  have e1 : T.pullbackConfig (M.applyGauge g c) x = WithLp.toLp 2 (transitionPotential branchedCoverMetric.orthonormalFrame (𝒜.chart (T.chartIndex x) ∘ T.coveringMap) (T.chosenLift x)
      (gaugeTransform (M.frame (T.chartIndex x)) (g (T.chartIndex x)) (c.potential (T.chartIndex x))) x,
      bifundamentalDoubletFirstRep.positiveAction (T.chosenLift x x) (bifundamentalDoubletFirstRep.groupAction (g (T.chartIndex x) (T.chartCoord x)) (c.matterField (T.chartIndex x) (T.chartCoord x)))) := rfl
  rw [e1, fieldGaugeTransform, transitionPotential_gaugeTransform hL.transition (hg.smooth _) (hg.mem_unitary _) hG _ hW]
  refine withLp_prod_ext (gaugeTransform_apply_eq_of_apply_eq _ _ rfl) ?_
  exact (groupAction_conj_positiveAction (chosenLift_self_mem_unitary T hD hx) _ _).symm

end

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)

theorem isOpen_overlap (a b : Fin 𝒜.numCharts) : IsOpen (𝒜.overlap a b) :=
  (𝒜.chart a).isOpen_inter_preimage_symm (𝒜.chart b).open_source

theorem fieldsRelatedByTransition_toFields_overlap {Y : Set X} (hY : IsOpen Y) {c : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsSmoothConfigurationOn Y c) (a b : Fin 𝒜.numCharts) :
    FieldsRelatedByTransition (M.frame a) (𝒜.overlap a b ∩ 𝒜.chartTargetOver Y a) (M.frame b) (𝒜.chartTargetOver Y b) (𝒜.transition a b) (B.liftedTransition a b) (c.toFields a) (c.toFields b) := by
  refine ⟨isTransition_restrict (M.isTransition a b) ((isOpen_overlap a b).inter (isOpen_chartTargetOver hY a)) inter_subset_left
    (isOpen_chartTargetOver hY b) inter_subset_left fun y hy => ⟨(M.isTransition a b).isLocalIsometry.mapsTo hy.1, ?_⟩,
    contDiffOn_toFields (B := B) c b (hc.contDiffOn_potential b) (hc.contDiffOn_matterField b), fun y hy => (hc.eq_transition_on_overlap a b y hy).1,
    fun y hy => (hc.eq_transition_on_overlap a b y hy).2⟩
  simp only [mem_preimage, FiniteAtlas.transition, Function.comp_apply, (𝒜.chart b).left_inv hy.1.2]
  exact hy.2.2

theorem configCocycle_apply (a b : Fin 𝒜.numCharts) (y : RealFourSpace) (w : FieldSpace) : B.configCocycle a b y w = fieldSymmetryAction (B.liftedTransition a b y) w := rfl

variable [Fact CoverCoordinateDeckProperties] [Fact TransitionGroupoidLaws] [Fact TubeChartPullbackViaAnyLift] [Fact OrthonormalFrameIsTubeBackground] [Fact FrameChangeActionProperties]

theorem pullbackField_toFields_sub (hD : B.HasDiagonalTransitions) {Y : Set X} (hY : IsOpen Y) {c c' : Configuration 𝒜 2 2 RepresentationSpace} (hc : M.IsSmoothConfigurationOn Y c)
    (hc' : M.IsSmoothConfigurationOn Y c') :
    B.configCocycle.IsSmoothSectionOn Y (c'.toFields - c.toFields) ∧ EqOn (T.pullbackField (c'.toFields - c.toFields)) (T.pullbackConfig c' - T.pullbackConfig c) (tube ρ ∩ T.coveringMap ⁻¹' Y) ∧
      (EqOn (T.pullbackConfig c') (T.pullbackConfig c) (tube ρ ∩ T.coveringMap ⁻¹' Y) → ∀ a, ∀ y ∈ 𝒜.chartTargetOver (Y ∩ T.coveringMap '' tube ρ) a,
        c'.potential a y = c.potential a y ∧ c'.matterField a y = c.matterField a y) := by
  have TS := (Fact.out : TransitionGroupoidLaws).transitionPotential_sub (r := 2) (s := 2)
  refine ⟨⟨fun a => (contDiffOn_toFields (B := B) c' a (hc'.contDiffOn_potential a) (hc'.contDiffOn_matterField a)).sub
    (contDiffOn_toFields (B := B) c a (hc.contDiffOn_potential a) (hc.contDiffOn_matterField a)), fun a b y hy => ?_⟩, fun x hx => ?_, ?_⟩
  · rw [configCocycle_apply, toFields_sub_apply, toFields_sub_apply, (hc'.eq_transition_on_overlap a b y hy).1, (hc.eq_transition_on_overlap a b y hy).1,
      (hc'.eq_transition_on_overlap a b y hy).2, (hc.eq_transition_on_overlap a b y hy).2, TS, fieldSymmetryAction_toLp]
    simp only [map_sub]; rfl
  · show fieldSymmetryAction (T.chosenLift x x) ((c'.toFields - c.toFields) (T.chartIndex x) (T.chartCoord x)) = T.pullbackConfig c' x - T.pullbackConfig c x
    rw [toFields_sub_apply, fieldSymmetryAction_toLp]
    refine withLp_prod_ext ?_ ?_
    · rw [WithLp.sub_fst]
      exact (TS _ _ _ _ _ x).symm
    · rw [WithLp.sub_snd]
      show bifundamentalDoubletFirstRep.positiveAction (T.chosenLift x x) (c'.matterField (T.chartIndex x) (T.chartCoord x) - c.matterField (T.chartIndex x) (T.chartCoord x)) = _
      rw [map_sub]; rfl
  · intro hE a y hy
    obtain ⟨hyU, hyY, x, hxT, hxy⟩ := hy
    have hsrc : T.coveringMap x ∈ (𝒜.chart a).source := by rw [hxy]; exact (𝒜.chart a).map_target hyU
    have hco : 𝒜.chart a (T.coveringMap x) = y := by rw [hxy]; exact (𝒜.chart a).right_inv hyU
    obtain ⟨k, W, hL, hW⟩ := ((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).1 a x ⟨hxT, hsrc⟩
    have hS := (((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 a W k hL).2 x hW Y hY (by rw [hxy]; exact hyY)
    have h1 := hS.1 c hc
    have h2 := hS.1 c' hc'
    have hE' := hE ⟨hxT, show T.coveringMap x ∈ Y by rw [hxy]; exact hyY⟩
    rw [h1, h2, hco] at hE'
    have hfst : transitionPotential branchedCoverMetric.orthonormalFrame (𝒜.chart a ∘ T.coveringMap) k (c'.potential a) x = transitionPotential branchedCoverMetric.orthonormalFrame (𝒜.chart a ∘ T.coveringMap) k (c.potential a) x :=
      congrArg WithLp.fst hE'
    have hsnd : bifundamentalDoubletFirstRep.positiveAction (k x) (c'.matterField a y) = bifundamentalDoubletFirstRep.positiveAction (k x) (c.matterField a y) := congrArg WithLp.snd hE'
    have hk := hL.transition.mem_unitary x hW
    refine ⟨?_, ?_⟩
    · have hd := TS branchedCoverMetric.orthonormalFrame (𝒜.chart a ∘ T.coveringMap) k (c'.potential a) (c.potential a) x
      rw [hfst, sub_self] at hd
      have hn := ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap (hL.transition.isLocalIsometry.norm_frameChange_apply x hW)
        ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary bifundamentalDoubletFirstRep_valid hk).2.2.1).1 (c'.potential a y - c.potential a y)
      simp only [Function.comp_apply, hco] at hd
      have hd' : pullbackTensorMap (SpinGaugeMonoid.frameChange k x) (InfinitesimalGaugeAlgebra.adjointAction (k x).2.2) (c'.potential a y - c.potential a y) = 0 := hd.symm
      rw [hd', norm_zero] at hn
      exact sub_eq_zero.1 (norm_eq_zero.1 hn.symm)
    · have := congrArg (bifundamentalDoubletFirstRep.positiveAction (star (k x))) hsnd
      rwa [positiveAction_star_positiveAction hk, positiveAction_star_positiveAction hk] at this

end
end MonopoleEquations.TransitionSymmetryActions
