import MonopoleEquations.ThinTubeGluing.InvariantLinearizedEquations
import MonopoleEquations.ThinTubeGluing.GaugeActionProperties
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace TubeSymmetryEquivariance
section
variable {L : DeckLattice} {ρ : ℝ} {e : Frame} {N : RealFourSpace → MatterSpace → EquationSpace} {h : GaugeAmbientAlgebra 2 2} {c : RealFourSpace → FieldSpace}

theorem isOpen_tube [Fact CoverCoordinateDeckProperties] (ρ : ℝ) : IsOpen (tube ρ) :=
  ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.1 ρ).1
theorem threeHalvesRadius_deckTransform [Fact CoverCoordinateDeckProperties] (L : DeckLattice) (a b : ℤ) (x : RealFourSpace) : threeHalvesRadius (L.deckTransform a b x) = threeHalvesRadius x :=
  (((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 L).2.2.2.2.1 a b x).1
theorem complexCoord_point [Fact CoverCoordinateDeckProperties] (u : ℂ) (δ μ : ℝ) : planeComplexCoord (ofCoords u δ μ) = u :=
  ((Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.1 u δ μ).1
theorem norm_cubeRootOfUnity [Fact CoverCoordinateDeckProperties] : ‖cubeRootOfUnity‖ = 1 := (Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ineffectiveKernel_spec [Fact CoverCoordinateDeckProperties] : ∀ γ ∈ ineffectiveKernel, star γ ∈ ineffectiveKernel ∧ (∀ g, γ * g = g * γ) ∧ InfinitesimalGaugeAlgebra.adjointAction γ = 1 ∧ γ * γ = 1 ∧
    (∀ γ' ∈ ineffectiveKernel, γ * γ' ∈ ineffectiveKernel ∧ (‖γ - γ'‖ < 2 → γ = γ')) ∧ bifundamentalDoubletFirstRep.IsIneffectiveCentral (1, 1, γ) ∧
    (∀ v, fieldSymmetryAction (1, 1, γ) v = v) ∧ ∀ y, equationSymmetryAction (1, 1, γ) y = y :=
  (Fact.out : CoverCoordinateDeckProperties).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem complexCoord_screwMotion [Fact CoverCoordinateDeckProperties] (x : RealFourSpace) : planeComplexCoord (L.screwMotion x) = cubeRootOfUnity * planeComplexCoord x := by
  show planeComplexCoord (ofCoords (cubeRootOfUnity ^ (1 : ℤ) * planeComplexCoord x) _ _) = _
  rw [complexCoord_point, zpow_one]
theorem complexCoord_translation [Fact CoverCoordinateDeckProperties] (x : RealFourSpace) : planeComplexCoord (L.translation x) = planeComplexCoord x := by
  show planeComplexCoord (ofCoords (cubeRootOfUnity ^ (0 : ℤ) * planeComplexCoord x) _ _) = _
  rw [complexCoord_point, zpow_zero, one_mul]
theorem screwMotion_mem_tube [Fact CoverCoordinateDeckProperties] {x : RealFourSpace} (hx : x ∈ tube ρ) : L.screwMotion x ∈ tube ρ := by
  show threeHalvesRadius (L.deckTransform 1 0 x) < ρ; rw [threeHalvesRadius_deckTransform]; exact hx
theorem translation_mem_tube [Fact CoverCoordinateDeckProperties] {x : RealFourSpace} (hx : x ∈ tube ρ) : L.translation x ∈ tube ρ := by
  show threeHalvesRadius (L.deckTransform 0 1 x) < ρ; rw [threeHalvesRadius_deckTransform]; exact hx

theorem rotationLift_mem_unitary [Fact FrameChangeActionProperties] (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) : rotationLift thirdTurnAngle h ∈ unitary (SpinGaugeMonoid 2 2) :=
  (Fact.out : FrameChangeActionProperties).2.2.2.2.1 thirdTurnAngle h hh
theorem fieldSymmetryAction_one [Fact FrameChangeActionProperties] (v : FieldSpace) : fieldSymmetryAction 1 v = v := (Fact.out : FrameChangeActionProperties).2.1 v
theorem equationSymmetryAction_one [Fact FrameChangeActionProperties] (y : EquationSpace) : equationSymmetryAction 1 y = y := (Fact.out : FrameChangeActionProperties).2.2.1 y

theorem isTransition_screwMotion (hB : IsTubeBackground L ρ e N) (hu : rotationLift thirdTurnAngle h ∈ unitary (SpinGaugeMonoid 2 2)) :
    IsTransition e (tube ρ) e (tube ρ) L.screwMotion (fun _ => rotationLift thirdTurnAngle h) :=
  ⟨hB.isTransition_screw.isLocalIsometry, contDiffOn_const, fun _ _ => hu⟩

theorem positiveAction_rotationLift (w : MatterSpace) : bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle h) w = bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle 1) (bifundamentalDoubletFirstRep.groupAction h w) := by
  show bifundamentalDoubletFirstRep.quaternionMul _ (bifundamentalDoubletFirstRep.groupAction h w) = bifundamentalDoubletFirstRep.quaternionMul _ (bifundamentalDoubletFirstRep.groupAction 1 (bifundamentalDoubletFirstRep.groupAction h w))
  rw [isQuaternionicUnitary_bifundamentalDoubletFirstRep.groupAction_one]; rfl

theorem rotationLift_one_mul : rotationLift thirdTurnAngle 1 * ((1, 1, h) : SpinGaugeMonoid 2 2) = rotationLift thirdTurnAngle h := by
  show ((quaternionExpJ (-thirdTurnAngle / 2) * 1, quaternionExpJ (thirdTurnAngle / 2) * 1, 1 * h) : SpinGaugeMonoid 2 2) = (quaternionExpJ (-thirdTurnAngle / 2), quaternionExpJ (thirdTurnAngle / 2), h)
  rw [mul_one, mul_one, one_mul]

theorem mk_one_one_mem_unitary {g : GaugeAmbientAlgebra 2 2} (hg : g ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    ((1, 1, g) : SpinGaugeMonoid 2 2) ∈ unitary (SpinGaugeMonoid 2 2) := by
  rw [Unitary.mem_iff] at hg ⊢
  refine ⟨?_, ?_⟩
  · show ((star 1 * 1, star 1 * 1, star g * g) : SpinGaugeMonoid 2 2) = (1, 1, 1)
    rw [hg.1]; simp
  · show ((1 * star 1, 1 * star 1, g * star g) : SpinGaugeMonoid 2 2) = (1, 1, 1)
    rw [hg.2]; simp

theorem screwMotion_equivariant_of_isTubeBackground [Fact FrameChangeActionProperties] [Fact CoverCoordinateDeckProperties] (hB : IsTubeBackground L ρ e N) (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) :
    ∀ x ∈ tube ρ, ∀ w, N x (bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle h) w) = equationSymmetryAction (rotationLift thirdTurnAngle h) (N (L.screwMotion x) w) := by
  intro x hx w
  rw [positiveAction_rotationLift, hB.map_screwLift x hx, hB.map_groupAction (L.screwMotion x) (screwMotion_mem_tube hx) h hh w, ← rotationLift_one_mul (h := h),
    ((Fact.out : FrameChangeActionProperties).1 _ _ (rotationLift_mem_unitary (one_mem (unitary (GaugeAmbientAlgebra 2 2)))) (mk_one_one_mem_unitary hh)).2.1]

theorem translation_equivariant_of_isTubeBackground [Fact FrameChangeActionProperties] (hB : IsTubeBackground L ρ e N) :
    ∀ x ∈ tube ρ, ∀ w, N x (bifundamentalDoubletFirstRep.positiveAction (1 : SpinGaugeMonoid 2 2) w) = equationSymmetryAction 1 (N (L.translation x) w) := by
  intro x hx w
  have : bifundamentalDoubletFirstRep.positiveAction (1 : SpinGaugeMonoid 2 2) w = w := by
    show bifundamentalDoubletFirstRep.quaternionMul 1 (bifundamentalDoubletFirstRep.groupAction 1 w) = w
    rw [isQuaternionicUnitary_bifundamentalDoubletFirstRep.groupAction_one, isQuaternionicUnitary_bifundamentalDoubletFirstRep.quaternionMul_one]; rfl
  rw [this, equationSymmetryAction_one, hB.eq_comp_translation x hx w]

end
end TubeSymmetryEquivariance
end MonopoleEquations
