import MonopoleEquations.ThinTubeGluing.PointwisePerturbationPullback
import MonopoleEquations.ConnectionsAndCurvature.TransitionConnectionCovariance
import MonopoleEquations.ConnectionsAndCurvature.GaugeTransformationAction
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.CoveringPushforward
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback

theorem transitionPotential_const (e : Frame) (ψ : RealFourSpace → RealFourSpace) (k : SpinGaugeMonoid 2 2) (A : GaugePotential 2 2) (x : RealFourSpace) :
    transitionPotential e ψ (fun _ => k) A x = pullbackTensorMap (SpinGaugeMonoid.frameChange (fun _ => k) x) (InfinitesimalGaugeAlgebra.adjointAction k.2.2) (A (ψ x)) := by
  have h := (Fact.out : TransitionGroupoidLaws).transitionPotential_sub e ψ (fun _ => k) A 0 x
  have hg : (SpinGaugeMonoid.gaugePart fun _ : RealFourSpace => k) = fun _ => k.2.2 := rfl
  have h0 : transitionPotential e ψ (fun _ => k) 0 x = 0 := by
    simp only [transitionPotential, hg]
    simp [gaugeTransform, pullbackPotential, Frame.directionalDeriv]
    rfl
  rw [h0, sub_zero] at h
  simpa [SpinGaugeMonoid.gaugePart] using h

theorem transitionPotential_id_one [Fact LocalIsometryNaturality] [Fact TwoFormDecomposition] [Fact LeftRightMulIsDoubleCover] {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U)
    (A : GaugePotential 2 2) (x : RealFourSpace) : transitionPotential e id (fun _ => (1 : SpinGaugeMonoid 2 2)) A x = A x := by
  have h := ((Fact.out : ConnectionTransitionCovariance).gaugeTransform_isTransition (g := fun _ => (1 : GaugeAmbientAlgebra 2 2)) he contDiffOn_const
    (fun _ _ => one_mem _)).2 A
  have e1 : (fun _ : RealFourSpace => (1 : SpinGaugeMonoid 2 2)) = fun x => ((1 : ℍ), (1 : ℍ), (fun _ : RealFourSpace => (1 : GaugeAmbientAlgebra 2 2)) x) := rfl
  rw [e1, h, GaugeTransformation.gaugeTransform_const_one]

theorem transitionPotential_deckTransform_eq_fst [Fact FrameChangeActionProperties] [Fact CoverCoordinateDeckProperties] {L : DeckLattice} {ρ : ℝ} {c' : RealFourSpace → FieldSpace} (hc : IsDeckEquivariantField L ρ screwMotionLift c')
    (m n : ℤ) {x : RealFourSpace} (hx : x ∈ tube ρ) :
    transitionPotential branchedCoverMetric.orthonormalFrame (L.deckTransform m n) (fun _ => screwMotionDiagonalLift m) (potentialPart c') x = (c' x).fst := by
  have DU := screwMotionDiagonalLift_mem_unitary
  have AX := fun k k' (hk : k ∈ unitary (SpinGaugeMonoid 2 2)) (hk' : k' ∈ unitary (SpinGaugeMonoid 2 2)) =>
    ((Fact.out : FrameChangeActionProperties).1 k k' hk hk').1
  have ind := eq_apply_deckTransform_of_equivariant (L := L) (ρ := ρ) c' (fun m u => fieldSymmetryAction (screwMotionDiagonalLift m) u)
    (fun u => by simp only [screwMotionDiagonalLift_zero]; exact (Fact.out : FrameChangeActionProperties).2.1 u)
    (fun m u => by rw [← screwMotionDiagonalLift_mul]; exact AX _ _ (DU m) (DU 1) u)
    (fun m u => by rw [sub_eq_add_neg, ← screwMotionDiagonalLift_mul]; exact AX _ _ (DU m) (DU (-1)) u)
    (fun u => by rw [← AX _ _ (DU _) (DU _), screwMotionDiagonalLift_mul]; norm_num; rw [screwMotionDiagonalLift_zero]; exact (Fact.out : FrameChangeActionProperties).2.1 u)
    (fun x hx => by rw [← rotationLift_screwMotionLift]; exact (hc x hx).1)
    (fun x hx => (hc x hx).2)
  rw [transitionPotential_const, ind m n x hx]
  rfl
end MonopoleEquations.CoveringPushforward
