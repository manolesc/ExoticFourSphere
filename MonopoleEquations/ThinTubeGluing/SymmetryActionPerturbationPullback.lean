import MonopoleEquations.ThinTubeGluing.PullbackPerturbationSymmetries
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.TransitionSymmetryActions
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

theorem star_real_smul (c : ℝ) (x : ℍ) : star (c • x) = c • star x := by
  ext <;> simp

local instance instStarModuleRealQuaternionOfTrivialStar : StarModule ℝ ℍ := ⟨star_real_smul⟩

theorem contDiff_star_spinGaugeMonoid : ContDiff ℝ ∞ (star : SpinGaugeMonoid 2 2 → SpinGaugeMonoid 2 2) :=
  (starL' ℝ : SpinGaugeMonoid 2 2 ≃L[ℝ] SpinGaugeMonoid 2 2).contDiff

theorem equationSymmetryAction_injective [Fact FrameChangeActionProperties] {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) {y y' : EquationSpace}
    (h : equationSymmetryAction k y = equationSymmetryAction k y') : y = y' := by
  have e : ∀ z, equationSymmetryAction (star k) (equationSymmetryAction k z) = z := fun z => by
    rw [← equationSymmetryAction_mul (Unitary.star_mem hk) hk, Unitary.star_mul_self_of_mem hk, (Fact.out : FrameChangeActionProperties).2.2.1]
  rw [← e y, h, e]

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)
variable [Fact CoverCoordinateDeckProperties] [Fact TransitionGroupoidLaws] [Fact TubeChartPullbackViaAnyLift] [Fact OrthonormalFrameIsTubeBackground] [Fact FrameChangeActionProperties]

theorem contDiffOn_pullbackPerturbation (hD : B.HasDiagonalTransitions) {N : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} (hN : IsEquivariantPointwisePerturbation B fun _ => N) :
    ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => T.pullbackPerturbation N p.1 p.2) (tube ρ ×ˢ univ) := by
  refine contDiffOn_of_locally_contDiffOn fun p hp => ?_
  obtain ⟨W, hL, hW⟩ := exists_diagonalLift_chosenLift T hD hp.1
  have hWo := isOpen_of_diagonalLift T hD hL
  refine ⟨W ×ˢ univ, hWo.prod isOpen_univ, ⟨hW, mem_univ _⟩, ?_⟩
  refine ContDiffOn.mono ?_ inter_subset_right
  have hk1 : ContDiffOn ℝ ∞ (fun q : RealFourSpace × MatterSpace => T.chosenLift p.1 q.1) (W ×ˢ univ) :=
    hL.transition.contDiffOn.comp contDiffOn_fst fun q hq => hq.1
  have hP : ContDiffOn ℝ ∞ (fun q : RealFourSpace × MatterSpace => bifundamentalDoubletFirstRep.positiveAction (star (T.chosenLift p.1 q.1)) q.2) (W ×ˢ univ) :=
    (contDiff_positiveAction.comp_contDiffOn (contDiff_star_spinGaugeMonoid.comp_contDiffOn hk1)).clm_apply contDiffOn_snd
  have hφ : ContDiffOn ℝ ∞ (fun q : RealFourSpace × MatterSpace => (𝒜.chart (T.chartIndex p.1) ∘ T.coveringMap) q.1) (W ×ˢ univ) :=
    hL.transition.isLocalIsometry.contDiffOn.comp contDiffOn_fst fun q hq => hq.1
  have hz : ContDiffOn ℝ ∞ (fun q : RealFourSpace × MatterSpace => ((0 : ℝ), (𝒜.chart (T.chartIndex p.1) ∘ T.coveringMap) q.1,
      bifundamentalDoubletFirstRep.positiveAction (star (T.chosenLift p.1 q.1)) q.2)) (W ×ˢ univ) := contDiffOn_const.prodMk (hφ.prodMk hP)
  have hNj := (hN.isSmoothFibreMapFamily.contDiffOn (T.chartIndex p.1)).comp hz fun q hq =>
    ⟨mem_univ _, hL.transition.isLocalIsometry.mapsTo hq.1, mem_univ _⟩
  refine ((contDiff_equationSymmetryAction.comp_contDiffOn hk1).clm_apply hNj).congr fun q hq => ?_
  exact pullbackPerturbation_apply_of_diagonalLift T hD hL hN hq.1 q.2

theorem isTubeBackground_pullbackPerturbation (hD : B.HasDiagonalTransitions) {N : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} (hN : IsEquivariantPointwisePerturbation B fun _ => N) : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame (T.pullbackPerturbation N) := by
  have W0 := (Fact.out : OrthonormalFrameIsTubeBackground) L ρ
  exact ⟨W0.isTransition_screw, W0.isTransition_translation, W0.volumeDensity_eq, W0.norm_covariantDeriv_radius_le_one, contDiffOn_pullbackPerturbation T hD hN, fun x hx g hg v => pullbackPerturbation_groupAction T hD hN hx hg v,
    fun x hx v => pullbackPerturbation_screwMotion T hD hN hx v, fun x hx v => pullbackPerturbation_translation T hD hN hx v⟩

theorem isPerturbedSolution_iff_fieldEquations_eq (c : Configuration 𝒜 2 2 RepresentationSpace) (N : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (hc : M.IsSmoothConfiguration c) :
    M.IsPerturbedSolution firstRepCouplings 0 N c ↔ ∀ a, ∀ y ∈ 𝒜.chartTarget a, periodicFieldEquations (M.frame a) (c.toFields a) y = N a y (c.matterField a y) := by
  constructor
  · rintro ⟨-, h⟩ a y hy
    have := h a y hy
    simp only [Pi.zero_apply, sub_zero] at this
    exact this
  · intro h
    refine ⟨hc, fun a y hy => ?_⟩
    simp only [Pi.zero_apply, sub_zero]
    exact h a y hy

theorem isPerturbedSolution_iff_and_solvesOn_pullbackConfig (hD : B.HasDiagonalTransitions) (c : Configuration 𝒜 2 2 RepresentationSpace) (N : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (hN : IsEquivariantPointwisePerturbation B fun _ => N)
    (hc : M.IsSmoothConfiguration c) :
    (M.IsPerturbedSolution firstRepCouplings 0 N c ↔ ∀ a, ∀ y ∈ 𝒜.chartTarget a, periodicFieldEquations (M.frame a) (c.toFields a) y = N a y (c.matterField a y)) ∧
    (M.IsPerturbedSolution firstRepCouplings 0 N c → SolvesOn branchedCoverMetric.orthonormalFrame (T.pullbackPerturbation N) (tube ρ) (T.pullbackConfig c)) ∧
    ∀ x ∈ tube ρ, periodicFieldEquations branchedCoverMetric.orthonormalFrame (T.pullbackConfig c) x = T.pullbackPerturbation N x (T.pullbackConfig c x).snd → ∀ a, T.coveringMap x ∈ (𝒜.chart a).source →
      periodicFieldEquations (M.frame a) (c.toFields a) (𝒜.chart a (T.coveringMap x)) = N a (𝒜.chart a (T.coveringMap x)) (c.matterField a (𝒜.chart a (T.coveringMap x))) := by
  have OA : LocalNotionsUnivIffAndRestrict := @Fact.out LocalNotionsUnivIffAndRestrict _
  have hcU : M.IsSmoothConfigurationOn univ c := (OA M firstRepCouplings c c).1.2 hc
  have hTT : tube ρ ∩ T.coveringMap ⁻¹' univ = tube ρ := by simp
  refine ⟨isPerturbedSolution_iff_fieldEquations_eq c N hc, fun hs => ⟨?_, fun x hx => ?_⟩, fun x hx he a ha => ?_⟩
  · have := contDiffOn_pullbackConfig T hD isOpen_univ hcU
    rwa [hTT] at this
  · obtain ⟨W, hL, hW⟩ := exists_diagonalLift_chosenLift T hD hx
    have hS := (((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 _ W _ hL).2 x hW univ isOpen_univ (mem_univ _)
    rw [(pullbackConfig_screwMotion_translation_globalize T hD isOpen_univ hcU ⟨hx, mem_univ _⟩).2.2.2.2.2]
    show equationSymmetryAction (T.chosenLift x x) (periodicFieldEquations (M.frame (T.chartIndex x)) (c.toFields (T.chartIndex x)) (T.chartCoord x)) =
      T.pullbackPerturbation N x (bifundamentalDoubletFirstRep.positiveAction (T.chosenLift x x) (c.matterField (T.chartIndex x) (T.chartCoord x)))
    rw [hS.2.2.2.2.2.1 N hN, (isPerturbedSolution_iff_fieldEquations_eq c N hc).1 hs (T.chartIndex x) (T.chartCoord x) ((𝒜.chart _).map_source (coveringMap_mem_chart_chartIndex_source T x))]
    rfl
  · obtain ⟨k, W, hL, hW⟩ := ((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).1 a x ⟨hx, ha⟩
    have hS := (((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 a W k hL).2 x hW univ isOpen_univ (mem_univ _)
    have R := fieldsRelatedByTransition_pullbackConfig_of_diagonalLift T hD hL isOpen_univ hcU
    have h1 := fieldEquations_eq_of_related R ⟨hW, mem_univ _⟩
    rw [h1, (hS.1 c hcU)] at he
    change _ = T.pullbackPerturbation N x (bifundamentalDoubletFirstRep.positiveAction (k x) (c.matterField a (𝒜.chart a (T.coveringMap x)))) at he
    rw [hS.2.2.2.2.2.1 N hN] at he
    exact equationSymmetryAction_injective (hL.transition.mem_unitary x hW) he

end
end MonopoleEquations.TransitionSymmetryActions
