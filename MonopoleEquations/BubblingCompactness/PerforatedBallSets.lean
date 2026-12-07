import MonopoleEquations.BubblingCompactness.PiecewiseOnBalls
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PiecewisePotentialGluing

section
variable {J : Type} [Fintype J] {x₀ : RealFourSpace} {ρ : ℝ} {p : J → RealFourSpace} {σ : J → ℝ}
  (hρ : 0 < ρ) (hσ : ∀ j, 0 < σ j) (hsub : ∀ j, ball (p j) (2 * σ j) ⊆ ball x₀ (ρ / 2))
  (hdisj : Pairwise fun i j => Disjoint (ball (p i) (2 * σ i)) (ball (p j) (2 * σ j)))

theorem isOpen_ball_diff_iUnion_closedBall (x₀ : RealFourSpace) (R : ℝ) (p : J → RealFourSpace) (t : J → ℝ) :
    IsOpen (ball x₀ R \ ⋃ j, closedBall (p j) (t j)) :=
  isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)

theorem isCompact_closedBall_diff_iUnion_ball (x₀ : RealFourSpace) (R : ℝ) (p : J → RealFourSpace) (t : J → ℝ) :
    IsCompact (closedBall x₀ R \ ⋃ j, ball (p j) (t j)) :=
  (isCompact_closedBall _ _).diff (isOpen_iUnion fun _ => isOpen_ball)

include hρ hσ in
theorem ball_diff_iUnion_closedBall_subset_widened : ball x₀ ρ \ ⋃ j, closedBall (p j) (σ j) ⊆
    ball x₀ (3 * ρ / 2) \ ⋃ j, closedBall (p j) (2 * σ j / 3) := by
  intro x hx
  simp only [Set.mem_sdiff, mem_ball, mem_closedBall, mem_iUnion, not_exists, not_le] at hx ⊢
  exact ⟨by linarith, fun j => by linarith [hx.2 j, hσ j]⟩

include hρ hσ in
theorem closedBall_diff_iUnion_ball_subset_widened : closedBall x₀ (5 * ρ / 4) \ ⋃ j, ball (p j) (4 * σ j / 5) ⊆
    ball x₀ (3 * ρ / 2) \ ⋃ j, closedBall (p j) (2 * σ j / 3) := by
  intro x hx
  simp only [Set.mem_sdiff, mem_ball, mem_closedBall, mem_iUnion, not_exists, not_le, not_lt] at hx ⊢
  exact ⟨by linarith, fun j => by linarith [hx.2 j, hσ j]⟩

theorem ball_diff_iUnion_closedBall_subset_closedBall_diff : ball x₀ ρ \ ⋃ j, closedBall (p j) (σ j) ⊆
    closedBall x₀ ρ \ ⋃ j, ball (p j) (σ j) := by
  intro x hx
  simp only [Set.mem_sdiff, mem_ball, mem_closedBall, mem_iUnion, not_exists, not_le, not_lt] at hx ⊢
  exact ⟨hx.1.le, fun j => (hx.2 j).le⟩

include hρ hσ in
theorem closedBall_diff_iUnion_ball_subset_double : closedBall x₀ ρ \ ⋃ j, ball (p j) (σ j) ⊆
    ball x₀ (2 * ρ) \ ⋃ j, closedBall (p j) (σ j / 2) := by
  intro x hx
  simp only [Set.mem_sdiff, mem_ball, mem_closedBall, mem_iUnion, not_exists, not_le, not_lt] at hx ⊢
  exact ⟨by linarith, fun j => by linarith [hx.2 j, hσ j]⟩

include hρ hσ hsub in
theorem outer_annulus_subset_ball_diff_iUnion : annulus x₀ (ρ / 2) (2 * ρ) ⊆ ball x₀ (2 * ρ) \ ⋃ j, closedBall (p j) (σ j / 2) := by
  intro x hx
  rw [mem_annulus] at hx
  simp only [Set.mem_sdiff, mem_ball, mem_closedBall, mem_iUnion, not_exists, not_le]
  refine ⟨hx.2, fun j => ?_⟩
  by_contra h; push_neg at h
  have := dist_lt_half_of_dist_lt_two_mul_radius hsub (j := j) (x := x) (by linarith [hσ j]); linarith

include hρ hσ hsub hdisj in
theorem inner_annulus_subset_ball_diff_iUnion (j : J) : annulus (p j) (σ j / 2) (2 * σ j) ⊆
    ball x₀ (2 * ρ) \ ⋃ j, closedBall (p j) (σ j / 2) := by
  intro x hx
  rw [mem_annulus] at hx
  simp only [Set.mem_sdiff, mem_ball, mem_closedBall, mem_iUnion, not_exists, not_le]
  have hc := dist_lt_half_of_dist_lt_two_mul_radius hsub hx.2
  refine ⟨by linarith, fun i => ?_⟩
  by_contra h; push_neg at h
  have hij : i = j := eq_of_dist_lt_two_mul_radius hsub hdisj (by linarith [hσ i]) hx.2
  subst hij; linarith

include hρ hσ in
theorem mem_annuli_or_mem_base_of_mem {x : RealFourSpace} (hx : x ∈ ball x₀ (3 * ρ / 2) \ ⋃ j, closedBall (p j) (2 * σ j / 3)) :
    x ∈ annulus x₀ (2 * ρ / 3) (3 * ρ / 2) ∨ (∃ j, x ∈ annulus (p j) (2 * σ j / 3) (3 * σ j / 2)) ∨
      x ∈ ball x₀ ρ \ ⋃ j, closedBall (p j) (σ j) := by
  simp only [Set.mem_sdiff, mem_ball, mem_closedBall, mem_iUnion, not_exists, not_le] at hx ⊢
  simp only [mem_annulus]
  by_cases h1 : ρ ≤ dist x x₀
  · left; exact ⟨by linarith, hx.1⟩
  · push_neg at h1
    by_cases h2 : ∃ j, dist x (p j) ≤ σ j
    · obtain ⟨j, hj⟩ := h2
      right; left; exact ⟨j, hx.2 j, by linarith [hσ j]⟩
    · push_neg at h2
      right; right; exact ⟨h1, h2⟩

theorem mem_annuli_of_mem_diff_closedBall_diff {x : RealFourSpace} (hx : x ∈ (ball x₀ (3 * ρ / 2) \ ⋃ j, closedBall (p j) (2 * σ j / 3)) \
    (closedBall x₀ (5 * ρ / 4) \ ⋃ j, ball (p j) (4 * σ j / 5))) :
    x ∈ annulus x₀ (5 * ρ / 4) (3 * ρ / 2) ∨ ∃ j, x ∈ annulus (p j) (2 * σ j / 3) (4 * σ j / 5) := by
  simp only [Set.mem_sdiff, mem_ball, mem_closedBall, mem_iUnion, not_exists, not_le, not_and,
    not_forall, not_lt] at hx
  simp only [mem_annulus]
  by_cases h1 : dist x x₀ ≤ 5 * ρ / 4
  · obtain ⟨j, hj⟩ := hx.2 h1
    right; exact ⟨j, hx.1.2 j, hj⟩
  · push_neg at h1; left; exact ⟨h1, hx.1.1⟩

include hρ hσ in
theorem mem_annuli_of_mem_diff_ball_diff {x : RealFourSpace} (hx : x ∈ (ball x₀ (3 * ρ / 2) \ ⋃ j, closedBall (p j) (2 * σ j / 3)) \
    (ball x₀ ρ \ ⋃ j, closedBall (p j) (σ j))) :
    x ∈ annulus x₀ (2 * ρ / 3) (3 * ρ / 2) ∨ ∃ j, x ∈ annulus (p j) (2 * σ j / 3) (3 * σ j / 2) := by
  simp only [Set.mem_sdiff, mem_ball, mem_closedBall, mem_iUnion, not_exists, not_le, not_and,
    not_forall, not_lt] at hx
  simp only [mem_annulus]
  by_cases h1 : ρ ≤ dist x x₀
  · left; exact ⟨by linarith, hx.1.1⟩
  · push_neg at h1
    obtain ⟨j, hj⟩ := hx.2 h1
    right; exact ⟨j, hx.1.2 j, by linarith [hσ j]⟩

end
end PiecewisePotentialGluing
end MonopoleEquations
