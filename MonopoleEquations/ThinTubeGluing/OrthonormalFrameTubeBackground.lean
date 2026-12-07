import MonopoleEquations.ThinTubeGluing.ThreeHalvesRadiusGradient
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions ScrewLatticeSymmetry

theorem orthonormalFrame_isTubeBackground [Fact CoverCoordinateDeckProperties] [Fact BranchedCoverMetricProperties] [Fact FrameChangeActionProperties] : OrthonormalFrameIsTubeBackground := by
  intro L ρ
  obtain ⟨hwf, hvol, -, -, -, -, -, -, -, -, hTT, -, -, -, -, hL, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  obtain ⟨-, -, -, -, hdk, hsm, -⟩ := hL L
  obtain ⟨-, -, -, -, hrotU, -⟩ := (Fact.out : FrameChangeActionProperties)
  have hS : branchedCoverMetric.orthonormalFrame.IsSmoothOn (tube ρ) :=
    ⟨(hTT ρ).1, hwf.contDiffOn.mono (subset_univ _), fun x _ => hwf.isInvertible x trivial⟩
  have hrot : (rotationLift thirdTurnAngle 1 : SpinGaugeMonoid 2 2) ∈ unitary (SpinGaugeMonoid 2 2) := hrotU thirdTurnAngle 1 (one_mem _)
  refine ⟨⟨⟨hS, hS, (hsm 1 0).1.contDiffOn, fun x hx => ?_, fun x _ v => ?_, fun x _ => fderiv_screwMotion_comp_orthonormalFrame L x⟩,
      contDiffOn_const, fun _ _ => hrot⟩,
    ⟨⟨hS, hS, (hsm 0 1).1.contDiffOn, fun x hx => ?_, fun x _ v => ?_, fun x _ => fderiv_translation_comp_orthonormalFrame L x⟩,
      contDiffOn_const, fun _ _ => one_mem _⟩,
    fun x _ => (hvol x).1, fun x _ h => norm_covariantDeriv_threeHalvesRadius_le_one x h, ?_, ?_, ?_, ?_⟩
  · show threeHalvesRadius (L.deckTransform 1 0 x) < ρ
    rw [(hdk 1 0 x).1]; exact hx
  · show ‖leftRightMulCLM (star (quaternionExpJ (-thirdTurnAngle / 2))) (star (quaternionExpJ (thirdTurnAngle / 2))) v‖ = ‖v‖
    exact (leftRightMulIsDoubleCover.2.2.1 _ _ (by rw [norm_star, norm_quaternionExpJ]) (by rw [norm_star, norm_quaternionExpJ])).1 v
  · show threeHalvesRadius (L.deckTransform 0 1 x) < ρ
    rw [(hdk 0 1 x).1]; exact hx
  · exact (leftRightMulIsDoubleCover.2.2.1 _ _ (by simp) (by simp)).1 v
  · simp only [Pi.zero_apply]; exact contDiffOn_const
  · intro x _ g _ v; simp
  · intro x _ v; simp
  · intro x _ v; simp

instance instFactOrthonormalFrameIsTubeBackground [Fact CoverCoordinateDeckProperties] [Fact BranchedCoverMetricProperties] [Fact FrameChangeActionProperties] :
    Fact OrthonormalFrameIsTubeBackground := ⟨orthonormalFrame_isTubeBackground⟩

end MonopoleEquations
