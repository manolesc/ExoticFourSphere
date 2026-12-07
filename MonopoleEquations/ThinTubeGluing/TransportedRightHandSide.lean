import MonopoleEquations.ThinTubeGluing.PullbackGaugeTransformation
import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibreAlgebraComponentMaps
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.CoveringPushforward
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback

variable [Fact FrameChangeActionProperties]

theorem bifundamentalDoubletFirstRep_isQuaternionicUnitary : bifundamentalDoubletFirstRep.IsQuaternionicUnitary := (Fact.out : BifundamentalDoubletFirstRepIsQuaternionicUnitary)

theorem positiveAction_mul (k k' : SpinGaugeMonoid 2 2) : bifundamentalDoubletFirstRep.positiveAction (k * k') = bifundamentalDoubletFirstRep.positiveAction k * bifundamentalDoubletFirstRep.positiveAction k' :=
  (((Fact.out : TransitionGroupoidLaws).action_mul bifundamentalDoubletFirstRep_isQuaternionicUnitary).2.2 k k').1

theorem positiveAction_one : bifundamentalDoubletFirstRep.positiveAction (1 : SpinGaugeMonoid 2 2) = 1 := ((Fact.out : TransitionGroupoidLaws).action_mul bifundamentalDoubletFirstRep_isQuaternionicUnitary).1

theorem positiveAction_mul_apply (k k' : SpinGaugeMonoid 2 2) (v : MatterSpace) :
    bifundamentalDoubletFirstRep.positiveAction (k * k') v = bifundamentalDoubletFirstRep.positiveAction k (bifundamentalDoubletFirstRep.positiveAction k' v) := by rw [positiveAction_mul]; rfl

theorem positiveAction_diagonalGaugeElement_mul {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k : SpinGaugeMonoid 2 2) :
    bifundamentalDoubletFirstRep.positiveAction (diagonalGaugeElement (ε : ℍ) (ε : ℍ) * k) = bifundamentalDoubletFirstRep.positiveAction k := by
  rw [positiveAction_mul, (isIneffectiveCentral_diagonalGaugeElement_of_sign hε).2.2.2.1, one_mul]

theorem equationSymmetryAction_diagonalGaugeElement_mul [Fact FieldEquationTransitionCovariance] {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k : SpinGaugeMonoid 2 2) :
    equationSymmetryAction (diagonalGaugeElement (ε : ℍ) (ε : ℍ) * k) = equationSymmetryAction k := by
  have h := (Fact.out : TransitionGroupoidLaws).transition_eq_of_isIneffectiveCentral (e := branchedCoverMetric.orthonormalFrame) (ψ := id) (ψ' := id) bifundamentalDoubletFirstRep_isQuaternionicUnitary (isIneffectiveCentral_diagonalGaugeElement_of_sign hε)
    (k := fun _ => k) (k' := fun _ => diagonalGaugeElement (ε : ℍ) (ε : ℍ) * k) (x := 0)
    (Filter.Eventually.of_forall fun _ => rfl) rfl
  obtain ⟨-, -, hM, -, hAd, h1, -⟩ := h
  simp only [SpinGaugeMonoid.gaugePart] at hAd
  simp only [equationSymmetryAction]
  rw [hM, hAd]
  rcases h1 with h1 | h1
  · rw [h1]
  · rw [h1, ((Fact.out : FieldEquationTransitionCovariance).selfDualTensorMap_comp (W := InfinitesimalGaugeAlgebra 2 2) (k.1) 1 (InfinitesimalGaugeAlgebra.adjointAction k.2.2) 1).2.2.1]

theorem star_diagonalGaugeElement {ε : ℝ} : star (diagonalGaugeElement (ε : ℍ) (ε : ℍ)) = diagonalGaugeElement (ε : ℍ) (ε : ℍ) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun i => ?_) ?_))
  · simp [diagonalGaugeElement]
  · simp [diagonalGaugeElement]
  · fin_cases i <;> simp [diagonalGaugeElement]
  · simp [diagonalGaugeElement]

theorem diagonalGaugeElement_mul_comm {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (k : SpinGaugeMonoid 2 2) :
    diagonalGaugeElement (ε : ℍ) (ε : ℍ) * k = k * diagonalGaugeElement (ε : ℍ) (ε : ℍ) := (isIneffectiveCentral_diagonalGaugeElement_of_sign hε).2.1 k

theorem equationSymmetryAction_mul_apply {k k' : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2)) (y : EquationSpace) :
    equationSymmetryAction (k * k') y = equationSymmetryAction k (equationSymmetryAction k' y) := ((Fact.out : FrameChangeActionProperties).1 k k' hk hk').2.1 y

theorem equationSymmetryAction_one_apply (y : EquationSpace) : equationSymmetryAction 1 y = y := (Fact.out : FrameChangeActionProperties).2.2.1 y

theorem star_mem_unitary_spinGaugeMonoid {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) : star k ∈ unitary (SpinGaugeMonoid 2 2) :=
  Unitary.star_mem hk

theorem mul_star_self_of_mem_unitary {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) : k * star k = 1 := (Unitary.mem_iff.1 hk).2
theorem star_mul_self_of_mem_unitary {k : SpinGaugeMonoid 2 2} (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) : star k * k = 1 := (Unitary.mem_iff.1 hk).1

def rhsTransportedByLift (Q : RealFourSpace → MatterSpace → EquationSpace) (k : SpinGaugeMonoid 2 2) (x : RealFourSpace) : MatterSpace → EquationSpace :=
  fun v => equationSymmetryAction (star k) (Q x (bifundamentalDoubletFirstRep.positiveAction k v))

theorem rotationLift_zero (h : GaugeAmbientAlgebra 2 2) : rotationLift 0 h = ((1 : ℍ), (1 : ℍ), h) := by
  simp [rotationLift, quaternionExpJ_zero]

theorem screwMotionDiagonalLift_one_eq_rotationLift_mul : screwMotionDiagonalLift 1 = rotationLift thirdTurnAngle 1 * ((1 : ℍ), (1 : ℍ), screwMotionLift) := by
  rw [← rotationLift_screwMotionLift, ← rotationLift_zero]
  have := ((Fact.out : FrameChangeActionProperties).2.2.2.2.2.1 thirdTurnAngle 0 1 screwMotionLift)
  rw [add_zero, one_mul] at this
  exact this

theorem positiveAction_gauge_eq_groupAction (g : GaugeAmbientAlgebra 2 2) (v : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction ((1 : ℍ), (1 : ℍ), g) v = bifundamentalDoubletFirstRep.groupAction g v := by
  simp [QuaternionicRepresentation.positiveAction, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]

theorem rhs_positiveAction_screwMotionDiagonalLift {L : DeckLattice} {ρ : ℝ} {Q : RealFourSpace → MatterSpace → EquationSpace} (hQ : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame Q) (hu : screwMotionLift ∈ unitary (GaugeAmbientAlgebra 2 2))
    {x : RealFourSpace} (hx : x ∈ tube ρ) (hdz : L.screwMotion x ∈ tube ρ) (w : MatterSpace) :
    Q x (bifundamentalDoubletFirstRep.positiveAction (screwMotionDiagonalLift 1) w) = equationSymmetryAction (screwMotionDiagonalLift 1) (Q (L.screwMotion x) w) := by
  have hr : rotationLift thirdTurnAngle 1 ∈ unitary (SpinGaugeMonoid 2 2) := (Fact.out : FrameChangeActionProperties).2.2.2.2.1 thirdTurnAngle 1 (one_mem _)
  have hg : ((1 : ℍ), (1 : ℍ), screwMotionLift) ∈ unitary (SpinGaugeMonoid 2 2) := by
    rw [← rotationLift_zero]; exact (Fact.out : FrameChangeActionProperties).2.2.2.2.1 0 screwMotionLift hu
  rw [screwMotionDiagonalLift_one_eq_rotationLift_mul, positiveAction_mul_apply, positiveAction_gauge_eq_groupAction, hQ.map_screwLift x hx, hQ.map_groupAction _ hdz screwMotionLift hu, equationSymmetryAction_mul_apply hr hg]

end MonopoleEquations.CoveringPushforward
