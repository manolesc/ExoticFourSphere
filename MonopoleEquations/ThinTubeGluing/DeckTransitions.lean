import MonopoleEquations.ThinTubeGluing.ScrewMotionDiagonalLift
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set Metric
noncomputable section
namespace MonopoleEquations.CoveringPushforward
open MonopoleEquations PlanarFieldEquations DeckPeriodicTubeSolutions QuasiChartPullback

theorem isTransition_of_frameChange_eq {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {k k' : RealFourSpace → SpinGaugeMonoid 2 2}
    (h : IsTransition e U e' U' ψ k) (hs : ContDiffOn ℝ ∞ k' U) (hu : ∀ x ∈ U, k' x ∈ unitary (SpinGaugeMonoid 2 2))
    (hO : ∀ x ∈ U, SpinGaugeMonoid.frameChange k' x = SpinGaugeMonoid.frameChange k x) : IsTransition e U e' U' ψ k' :=
  ⟨⟨h.isLocalIsometry.source_smoothOn, h.isLocalIsometry.target_smoothOn, h.isLocalIsometry.contDiffOn, h.isLocalIsometry.mapsTo, fun x hx v => by rw [hO x hx]; exact h.isLocalIsometry.norm_frameChange_apply x hx v,
    fun x hx => by rw [hO x hx]; exact h.isLocalIsometry.fderiv_comp_frame_eq x hx⟩, hs, hu⟩

section
variable [Fact CoverCoordinateDeckProperties]
theorem deckTransform_smoothAction_preserves_threeHalvesRadius (L : DeckLattice) : (∀ x, L.deckTransform 0 0 x = x) ∧
    (∀ a b a' b' x, L.deckTransform a b (L.deckTransform a' b' x) = L.deckTransform (a + a') (b + b') x) ∧
    (∀ a b x, threeHalvesRadius (L.deckTransform a b x) = threeHalvesRadius x) ∧ (∀ a b, ContDiff ℝ ∞ (L.deckTransform a b)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h16, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  obtain ⟨-, -, h0, hc, hs, hd, -⟩ := h16 L
  exact ⟨h0, hc, fun a b x => (hs a b x).1, fun a b => (hd a b).1⟩

theorem isOpen_tube (ρ : ℝ) : IsOpen (tube ρ) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := (Fact.out : CoverCoordinateDeckProperties)
  exact (h11 ρ).1

theorem deckTransform_mem_tube {L : DeckLattice} {ρ : ℝ} {x : RealFourSpace} (hx : x ∈ tube ρ) (a b : ℤ) : L.deckTransform a b x ∈ tube ρ := by
  show threeHalvesRadius _ < ρ; rw [(deckTransform_smoothAction_preserves_threeHalvesRadius L).2.2.1]; exact hx
end

def IsDeckTransition (L : DeckLattice) (ρ : ℝ) (m n : ℤ) : Prop :=
  IsTransition branchedCoverMetric.orthonormalFrame (tube ρ) branchedCoverMetric.orthonormalFrame (tube ρ) (L.deckTransform m n) (fun _ => screwMotionDiagonalLift m)

section
variable [Fact CoverCoordinateDeckProperties] [Fact OrthonormalFrameIsTubeBackground] [Fact LeftRightMulIsDoubleCover] (L : DeckLattice) (ρ : ℝ)

theorem isDeckTransition_add {m n m' n' : ℤ} (h : IsDeckTransition L ρ m n) (h' : IsDeckTransition L ρ m' n') : IsDeckTransition L ρ (m + m') (n + n') := by
  have c := ((Fact.out : TransitionGroupoidLaws).isTransition_comp_and_potential_comp h h').1
  have e1 : (L.deckTransform m' n' ∘ L.deckTransform m n) = L.deckTransform (m + m') (n + n') := by
    funext x; simp only [Function.comp_apply, (deckTransform_smoothAction_preserves_threeHalvesRadius L).2.1]; congr 1 <;> ring
  rw [e1] at c
  simpa [IsDeckTransition, screwMotionDiagonalLift_mul] using c

theorem isDeckTransition_one_zero : IsDeckTransition L ρ 1 0 := by
  have h := (Fact.out : OrthonormalFrameIsTubeBackground) L ρ
  refine isTransition_of_frameChange_eq h.isTransition_screw contDiffOn_const (fun _ _ => screwMotionDiagonalLift_mem_unitary 1) fun x _ => ?_
  simp [SpinGaugeMonoid.frameChange, screwMotionDiagonalLift, diagonalGaugeElement, rotationLift]

theorem isDeckTransition_zero_one : IsDeckTransition L ρ 0 1 := by
  have h := (Fact.out : OrthonormalFrameIsTubeBackground) L ρ
  refine isTransition_of_frameChange_eq h.isTransition_translation contDiffOn_const (fun _ _ => screwMotionDiagonalLift_mem_unitary 0) fun x _ => ?_
  rw [screwMotionDiagonalLift_zero]

theorem isDeckTransition_neg_one_zero : IsDeckTransition L ρ (-1) 0 := by
  have h := (Fact.out : TransitionGroupoidLaws).isTransition_inv (isDeckTransition_one_zero L ρ) ((deckTransform_smoothAction_preserves_threeHalvesRadius L).2.2.2 (-1) 0).contDiffOn
    (fun y hy => deckTransform_mem_tube hy _ _) (fun y _ => by
      show L.deckTransform 1 0 (L.deckTransform (-1) 0 y) = y
      rw [(deckTransform_smoothAction_preserves_threeHalvesRadius L).2.1]; norm_num; exact (deckTransform_smoothAction_preserves_threeHalvesRadius L).1 y)
  refine isTransition_of_frameChange_eq h contDiffOn_const (fun _ _ => screwMotionDiagonalLift_mem_unitary _) fun x _ => ?_
  simp [SpinGaugeMonoid.frameChange, screwMotionDiagonalLift, diagonalGaugeElement, star_quaternionExpJ, neg_div]

theorem isDeckTransition_zero_neg_one : IsDeckTransition L ρ 0 (-1) := by
  have h := (Fact.out : TransitionGroupoidLaws).isTransition_inv (isDeckTransition_zero_one L ρ) ((deckTransform_smoothAction_preserves_threeHalvesRadius L).2.2.2 0 (-1)).contDiffOn
    (fun y hy => deckTransform_mem_tube hy _ _) (fun y _ => by
      show L.deckTransform 0 1 (L.deckTransform 0 (-1) y) = y
      rw [(deckTransform_smoothAction_preserves_threeHalvesRadius L).2.1]; norm_num; exact (deckTransform_smoothAction_preserves_threeHalvesRadius L).1 y)
  refine isTransition_of_frameChange_eq h contDiffOn_const (fun _ _ => screwMotionDiagonalLift_mem_unitary _) fun x _ => ?_
  simp [SpinGaugeMonoid.frameChange, screwMotionDiagonalLift, diagonalGaugeElement, star_quaternionExpJ, neg_div]

theorem isDeckTransition_zero_zero : IsDeckTransition L ρ 0 0 := by simpa using isDeckTransition_add L ρ (isDeckTransition_one_zero L ρ) (isDeckTransition_neg_one_zero L ρ)

theorem isDeckTransition (m n : ℤ) : IsDeckTransition L ρ m n := by
  have hm : ∀ m : ℤ, IsDeckTransition L ρ m 0 := fun m => by
    induction m using Int.induction_on with
    | zero => exact isDeckTransition_zero_zero L ρ
    | succ i ih => simpa using isDeckTransition_add L ρ ih (isDeckTransition_one_zero L ρ)
    | pred i ih => simpa [sub_eq_add_neg] using isDeckTransition_add L ρ ih (isDeckTransition_neg_one_zero L ρ)
  have hn : ∀ n : ℤ, IsDeckTransition L ρ 0 n := fun n => by
    induction n using Int.induction_on with
    | zero => exact isDeckTransition_zero_zero L ρ
    | succ i ih => simpa using isDeckTransition_add L ρ ih (isDeckTransition_zero_one L ρ)
    | pred i ih => simpa [sub_eq_add_neg] using isDeckTransition_add L ρ ih (isDeckTransition_zero_neg_one L ρ)
  simpa using isDeckTransition_add L ρ (hm m) (hn n)
end

end MonopoleEquations.CoveringPushforward
