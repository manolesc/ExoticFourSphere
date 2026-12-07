import MonopoleEquations.ThinTubeGluing.TransportedRightHandSide
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.CoveringPushforward
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback

variable [Fact FrameChangeActionProperties]

theorem rhsTransportedByLift_isDeckInvariant [Fact CoverCoordinateDeckProperties] [Fact FieldEquationTransitionCovariance] {L : DeckLattice} {ρ : ℝ} {Q : RealFourSpace → MatterSpace → EquationSpace}
    (hQ : IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame Q) (hu : screwMotionLift ∈ unitary (GaugeAmbientAlgebra 2 2)) : IsDeckInvariant (L := L) (ρ := ρ) (rhsTransportedByLift Q) := by
  have DU := screwMotionDiagonalLift_mem_unitary
  have ind := eq_apply_deckTransform_of_equivariant (L := L) (ρ := ρ) Q
    (fun m f => fun v => equationSymmetryAction (screwMotionDiagonalLift m) (f (bifundamentalDoubletFirstRep.positiveAction (star (screwMotionDiagonalLift m)) v)))
    (fun u => by funext v; simp [screwMotionDiagonalLift_zero, positiveAction_one, equationSymmetryAction_one_apply])
    (fun m u => by
      funext v; dsimp only
      rw [← screwMotionDiagonalLift_mul, star_mul, positiveAction_mul_apply, equationSymmetryAction_mul_apply (DU m) (DU 1)])
    (fun m u => by
      funext v; dsimp only
      rw [sub_eq_add_neg, ← screwMotionDiagonalLift_mul, star_mul, positiveAction_mul_apply, equationSymmetryAction_mul_apply (DU m) (DU (-1))])
    (fun u => by
      funext v; dsimp only
      rw [← equationSymmetryAction_mul_apply (DU _) (DU _), ← positiveAction_mul_apply, ← star_mul, screwMotionDiagonalLift_mul]
      norm_num
      rw [screwMotionDiagonalLift_zero, star_one, positiveAction_one, equationSymmetryAction_one_apply]; rfl)
    (fun x hx => by
      funext v
      rw [← rhs_positiveAction_screwMotionDiagonalLift hQ hu hx (deckTransform_mem_tube hx 1 0), ← positiveAction_mul_apply, mul_star_self_of_mem_unitary (DU 1), positiveAction_one]; rfl)
    (fun x hx => funext fun v => hQ.eq_comp_translation x hx v)
  intro m n ε hε x hx k hk
  funext v
  simp only [rhsTransportedByLift]
  have e1 : star (screwMotionDiagonalLift m * k) * screwMotionDiagonalLift m = star k := by rw [star_mul, mul_assoc, star_mul_self_of_mem_unitary (DU m), mul_one]
  have e2 : star (screwMotionDiagonalLift m) * (screwMotionDiagonalLift m * k) = k := by rw [← mul_assoc, star_mul_self_of_mem_unitary (DU m), one_mul]
  rw [positiveAction_diagonalGaugeElement_mul hε, star_mul, star_diagonalGaugeElement, ← diagonalGaugeElement_mul_comm hε, equationSymmetryAction_diagonalGaugeElement_mul hε, congrFun (ind m n x hx) _]
  rw [← equationSymmetryAction_mul_apply (star_mem_unitary_spinGaugeMonoid (mul_mem (DU m) hk)) (DU m), ← positiveAction_mul_apply, e1, e2]

end MonopoleEquations.CoveringPushforward
