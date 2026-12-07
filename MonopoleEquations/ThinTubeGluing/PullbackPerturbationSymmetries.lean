import MonopoleEquations.ThinTubeGluing.PullbackSmoothness
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraComponentMaps
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set
noncomputable section
namespace MonopoleEquations.TransitionSymmetryActions
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions

theorem tupleRep_equationAction_eq (g : GaugeAmbientAlgebra 2 2) (w : EquationSpace) : (bifundamentalDoubletFirstRep.gaugeToFibreAlgebra g).actOnEquation w = equationSymmetryAction (1, 1, g) w := by
  rw [FibreAlgebra.actOnEquation, QuaternionicRepresentation.gaugeToFibreAlgebra, MonopoleEquations.FibreAlgebraLinearMaps.adjointPart_mk, MonopoleEquations.FibreAlgebraLinearMaps.negativePart_mk, equationSymmetryAction_toLp]
  simp only [QuaternionicRepresentation.negativeAction, bifundamentalDoubletFirstRep_valid.quaternionMul_one, one_mul]
  rfl

theorem positiveAction_one_one (g : GaugeAmbientAlgebra 2 2) : bifundamentalDoubletFirstRep.positiveAction ((1, 1, g) : SpinGaugeMonoid 2 2) = bifundamentalDoubletFirstRep.groupAction g := by
  simp only [QuaternionicRepresentation.positiveAction, bifundamentalDoubletFirstRep_valid.quaternionMul_one, one_mul]

theorem one_one_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) : ((1, 1, g) : SpinGaugeMonoid 2 2) ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [Unitary.mem_iff] at hg ⊢
  exact ⟨Prod.ext (by simp) (Prod.ext (by simp) (by simpa using hg.1)),
    Prod.ext (by simp) (Prod.ext (by simp) (by simpa using hg.2))⟩

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
  {M : CompatibleMetric B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart M Ω L ρ)
variable [Fact CoverCoordinateDeckProperties] [Fact TransitionGroupoidLaws] [Fact TubeChartPullbackViaAnyLift] [Fact OrthonormalFrameIsTubeBackground] [Fact FrameChangeActionProperties]

theorem pullbackPerturbation_apply_of_diagonalLift (hD : B.HasDiagonalTransitions) {b W k} (hL : T.DiagonalLift b W k) {N : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} (hN : IsEquivariantPointwisePerturbation B fun _ => N)
    {x : RealFourSpace} (hx : x ∈ W) (w : MatterSpace) :
    T.pullbackPerturbation N x w = equationSymmetryAction (k x) (N b (𝒜.chart b (T.coveringMap x)) (bifundamentalDoubletFirstRep.positiveAction (star (k x)) w)) := by
  have hS := (((Fact.out : TubeChartPullbackViaAnyLift) X 𝒜 B M Ω L ρ T hD).2 b W k hL).2 x hx univ isOpen_univ (mem_univ _)
  rw [← hS.2.2.2.2.2.1 N hN, positiveAction_positiveAction_star (hL.transition.mem_unitary x hx)]

theorem pullbackPerturbation_groupAction (hD : B.HasDiagonalTransitions) {N : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} (hN : IsEquivariantPointwisePerturbation B fun _ => N) {x : RealFourSpace} (hx : x ∈ tube ρ)
    {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) (v : MatterSpace) :
    T.pullbackPerturbation N x (bifundamentalDoubletFirstRep.groupAction g v) = equationSymmetryAction (1, 1, g) (T.pullbackPerturbation N x v) := by
  have hk := chosenLift_self_mem_unitary T hD hx
  have hks : star (T.chosenLift x x) ∈ unitary (SpinGaugeMonoid 2 2) := Unitary.star_mem hk
  have h3 : (T.chosenLift x x).2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) := ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary bifundamentalDoubletFirstRep_valid hk).2.2.2.2.2.1
  have hg' : star (T.chosenLift x x).2.2 * g * (T.chosenLift x x).2.2 ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Unitary.star_mem h3) hg) h3
  have e1 : bifundamentalDoubletFirstRep.positiveAction (star (T.chosenLift x x)) (bifundamentalDoubletFirstRep.groupAction g v) =
      bifundamentalDoubletFirstRep.groupAction (star (T.chosenLift x x).2.2 * g * (T.chosenLift x x).2.2) (bifundamentalDoubletFirstRep.positiveAction (star (T.chosenLift x x)) v) := by
    have := groupAction_conj_positiveAction hks g v
    simp only [Prod.snd_star, star_star] at this
    exact this.symm
  have e2 : (1, 1, g) * T.chosenLift x x = T.chosenLift x x * (1, 1, star (T.chosenLift x x).2.2 * g * (T.chosenLift x x).2.2) := by
    refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
    simp only [Prod.snd_mul]
    rw [← mul_assoc, ← mul_assoc, Unitary.mul_star_self_of_mem h3, one_mul]
  show equationSymmetryAction (T.chosenLift x x) (N (T.chartIndex x) (T.chartCoord x) (bifundamentalDoubletFirstRep.positiveAction (star (T.chosenLift x x)) (bifundamentalDoubletFirstRep.groupAction g v))) =
    equationSymmetryAction (1, 1, g) (equationSymmetryAction (T.chosenLift x x) (N (T.chartIndex x) (T.chartCoord x) (bifundamentalDoubletFirstRep.positiveAction (star (T.chosenLift x x)) v)))
  rw [e1, hN.apply_groupAction_eq 0 _ (T.chartCoord x) ((𝒜.chart _).map_source (coveringMap_mem_chart_chartIndex_source T x)) _ hg', tupleRep_equationAction_eq, ← equationSymmetryAction_mul (one_one_mem_unitary hg) hk, e2,
    equationSymmetryAction_mul hk (one_one_mem_unitary hg')]

theorem pullbackPerturbation_deck (hD : B.HasDiagonalTransitions) {N : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} (hN : IsEquivariantPointwisePerturbation B fun _ => N) (i : Fin 2) {x : RealFourSpace}
    (hx : x ∈ tube ρ) (w : MatterSpace) :
    T.pullbackPerturbation N x (bifundamentalDoubletFirstRep.positiveAction (deckGeneratorLift i) w) = equationSymmetryAction (deckGeneratorLift i) (T.pullbackPerturbation N (deckGenerator L i x) w) := by
  obtain ⟨b, W, k, W', hL, hdW, hL', hxW', -, hψ, -⟩ := exists_diagonalLift_deckGenerator T hD i hx
  have hk := hL.transition.mem_unitary _ hdW
  rw [pullbackPerturbation_apply_of_diagonalLift T hD hL' hN hxW', pullbackPerturbation_apply_of_diagonalLift T hD hL hN hdW, hψ]
  rw [star_mul, positiveAction_mul, ContinuousLinearMap.mul_apply, positiveAction_star_positiveAction (deckGeneratorLift_mem_unitary i),
    equationSymmetryAction_mul (deckGeneratorLift_mem_unitary i) hk]

theorem pullbackPerturbation_screwMotion (hD : B.HasDiagonalTransitions) {N : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} (hN : IsEquivariantPointwisePerturbation B fun _ => N) {x : RealFourSpace} (hx : x ∈ tube ρ)
    (v : MatterSpace) : T.pullbackPerturbation N x (bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle 1) v) = equationSymmetryAction (rotationLift thirdTurnAngle 1) (T.pullbackPerturbation N (L.screwMotion x) v) := by
  have hu := screwMotionLift_mem_unitary
  have hsplit : rotationLift thirdTurnAngle screwMotionLift = rotationLift thirdTurnAngle 1 * (1, 1, screwMotionLift) :=
    Prod.ext (by simp [rotationLift]) (Prod.ext (by simp [rotationLift]) (by simp [rotationLift]))
  have e3 : bifundamentalDoubletFirstRep.groupAction screwMotionLift (bifundamentalDoubletFirstRep.groupAction (star screwMotionLift) v) = v := by
    rw [← ContinuousLinearMap.mul_apply, ← bifundamentalDoubletFirstRep_valid.groupAction_mul, Unitary.mul_star_self_of_mem hu,
      bifundamentalDoubletFirstRep_valid.groupAction_one]; rfl
  have hv : bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle screwMotionLift) (bifundamentalDoubletFirstRep.groupAction (star screwMotionLift) v) = bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle 1) v := by
    rw [hsplit, positiveAction_mul, positiveAction_one_one]
    show bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle 1) (bifundamentalDoubletFirstRep.groupAction screwMotionLift (bifundamentalDoubletFirstRep.groupAction (star screwMotionLift) v)) = _
    rw [e3]
  have hdz : L.screwMotion x ∈ tube ρ := deckTransform_mem_tube hx 1 0
  have h1 := pullbackPerturbation_deck T hD hN 0 hx (bifundamentalDoubletFirstRep.groupAction (star screwMotionLift) v)
  have h2 := pullbackPerturbation_groupAction T hD hN hdz hu (bifundamentalDoubletFirstRep.groupAction (star screwMotionLift) v)
  rw [e3] at h2
  change T.pullbackPerturbation N x (bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle screwMotionLift) _) = equationSymmetryAction (rotationLift thirdTurnAngle screwMotionLift) (T.pullbackPerturbation N (L.screwMotion x) _) at h1
  rw [← hv, h1, hsplit, equationSymmetryAction_mul (rotationLift_mem_unitary thirdTurnAngle (one_mem _)) (one_one_mem_unitary hu), ← h2]

theorem pullbackPerturbation_translation (hD : B.HasDiagonalTransitions) {N : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)} (hN : IsEquivariantPointwisePerturbation B fun _ => N) {x : RealFourSpace} (hx : x ∈ tube ρ)
    (v : MatterSpace) : T.pullbackPerturbation N x v = T.pullbackPerturbation N (L.translation x) v := by
  have h1 := pullbackPerturbation_deck T hD hN 1 hx v
  change T.pullbackPerturbation N x (bifundamentalDoubletFirstRep.positiveAction 1 v) = equationSymmetryAction 1 (T.pullbackPerturbation N (L.translation x) v) at h1
  rw [((Fact.out : TransitionGroupoidLaws).action_mul bifundamentalDoubletFirstRep_valid).1, (Fact.out : FrameChangeActionProperties).2.2.1] at h1
  exact h1

end
end MonopoleEquations.TransitionSymmetryActions
