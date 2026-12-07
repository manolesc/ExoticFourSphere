import MonopoleEquations.BubblingCompactness.GluedPotentialChargeDensity
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PiecewisePotentialGluing

theorem contDiffOn_of_locally_eqOn {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : RealFourSpace → X}
    {Ω : Set RealFourSpace} (h : ∀ x ∈ Ω, ∃ (U : Set RealFourSpace) (g : RealFourSpace → X), IsOpen U ∧ x ∈ U ∧
      ContDiffOn ℝ ∞ g U ∧ EqOn f g U) : ContDiffOn ℝ ∞ f Ω := by
  intro x hx
  obtain ⟨U, g, hU, hxU, hg, hfg⟩ := h x hx
  exact ((hg.contDiffAt (hU.mem_nhds hxU)).congr_of_eventuallyEq
    (eventuallyEq_of_mem (hU.mem_nhds hxU) hfg)).contDiffWithinAt

theorem mem_annulus {p x : RealFourSpace} {a b : ℝ} : x ∈ annulus p a b ↔ a < dist x p ∧ dist x p < b := by
  simp [annulus, and_comm]

theorem isOpen_annulus (p : RealFourSpace) (a b : ℝ) : IsOpen (annulus p a b) :=
  isOpen_ball.sdiff isClosed_closedBall

section
variable {J X : Type} [Fintype J]

open Classical in
def piecewiseOnBalls (x₀ : RealFourSpace) (ρ : ℝ) (p : J → RealFourSpace) (σ : J → ℝ) (Bo : RealFourSpace → X) (B : J → RealFourSpace → X) (B0 : RealFourSpace → X)
    (x : RealFourSpace) : X :=
  if ρ ≤ dist x x₀ then Bo x else if h : ∃ j, dist x (p j) < σ j then B h.choose x else B0 x

variable {x₀ : RealFourSpace} {ρ : ℝ} {p : J → RealFourSpace} {σ : J → ℝ}
  (hρ : 0 < ρ) (hσ : ∀ j, 0 < σ j) (hsub : ∀ j, ball (p j) (2 * σ j) ⊆ ball x₀ (ρ / 2))
  (hdisj : Pairwise fun i j => Disjoint (ball (p i) (2 * σ i)) (ball (p j) (2 * σ j)))
  (Bo : RealFourSpace → X) (B : J → RealFourSpace → X) (B0 : RealFourSpace → X)
include hsub

theorem dist_lt_half_of_dist_lt_two_mul_radius {x : RealFourSpace} {j : J} (h : dist x (p j) < 2 * σ j) : dist x x₀ < ρ / 2 :=
  hsub j (mem_ball.2 h)

include hdisj in
theorem eq_of_dist_lt_two_mul_radius {x : RealFourSpace} {i j : J} (hi : dist x (p i) < 2 * σ i) (hj : dist x (p j) < 2 * σ j) :
    i = j := by
  by_contra hne
  exact Set.disjoint_left.1 (hdisj hne) (mem_ball.2 hi) (mem_ball.2 hj)

omit hsub in
theorem piecewiseOnBalls_of_le_dist {x : RealFourSpace} (h : ρ ≤ dist x x₀) : piecewiseOnBalls x₀ ρ p σ Bo B B0 x = Bo x := by
  simp [piecewiseOnBalls, h]

include hρ hσ hdisj in
theorem piecewiseOnBalls_of_dist_lt {x : RealFourSpace} {j : J} (h : dist x (p j) < σ j) : piecewiseOnBalls x₀ ρ p σ Bo B B0 x = B j x := by
  have h2 : dist x (p j) < 2 * σ j := by linarith [hσ j]
  have hc := dist_lt_half_of_dist_lt_two_mul_radius hsub h2
  have hnot : ¬ ρ ≤ dist x x₀ := by linarith
  have hex : ∃ j, dist x (p j) < σ j := ⟨j, h⟩
  have hch : hex.choose = j := eq_of_dist_lt_two_mul_radius hsub hdisj (by linarith [hex.choose_spec, hσ hex.choose]) h2
  simp only [piecewiseOnBalls, hnot, if_false, dif_pos hex, hch]

omit hsub in
theorem piecewiseOnBalls_of_forall_le_dist {x : RealFourSpace} (h : dist x x₀ < ρ) (hj : ∀ j, σ j ≤ dist x (p j)) :
    piecewiseOnBalls x₀ ρ p σ Bo B B0 x = B0 x := by
  have hnot : ¬ ρ ≤ dist x x₀ := by linarith
  have hex : ¬ ∃ j, dist x (p j) < σ j := fun ⟨j, hj'⟩ => by linarith [hj j]
  simp only [piecewiseOnBalls, hnot, if_false, dif_neg hex]

include hρ hσ in
theorem piecewiseOnBalls_eqOn_outer_annulus_of_eqOn (h : EqOn Bo B0 (annulus x₀ (2 * ρ / 3) (11 * ρ / 10))) :
    EqOn (piecewiseOnBalls x₀ ρ p σ Bo B B0) Bo (annulus x₀ (2 * ρ / 3) (3 * ρ / 2)) := by
  intro x hx
  rw [mem_annulus] at hx
  by_cases hc : ρ ≤ dist x x₀
  · exact piecewiseOnBalls_of_le_dist Bo B B0 hc
  · push_neg at hc
    have hj : ∀ j, σ j ≤ dist x (p j) := by
      intro j; by_contra hlt; push_neg at hlt
      have := dist_lt_half_of_dist_lt_two_mul_radius hsub (j := j) (x := x) (by linarith [hσ j]); linarith
    rw [piecewiseOnBalls_of_forall_le_dist Bo B B0 hc hj]
    exact (h (mem_annulus.2 ⟨hx.1, by linarith⟩)).symm

include hρ hσ hdisj in
theorem piecewiseOnBalls_eqOn_inner_annulus_of_eqOn (j : J) (h : EqOn (B j) B0 (annulus (p j) (9 * σ j / 10) (3 * σ j / 2))) :
    EqOn (piecewiseOnBalls x₀ ρ p σ Bo B B0) (B j) (annulus (p j) (2 * σ j / 3) (3 * σ j / 2)) := by
  intro x hx
  rw [mem_annulus] at hx
  by_cases hc : dist x (p j) < σ j
  · exact piecewiseOnBalls_of_dist_lt hρ hσ hsub hdisj Bo B B0 hc
  · push_neg at hc
    have h2 : dist x (p j) < 2 * σ j := by linarith [hσ j]
    have hcen := dist_lt_half_of_dist_lt_two_mul_radius hsub h2
    have hi : ∀ i, σ i ≤ dist x (p i) := by
      intro i
      by_cases hij : i = j
      · subst hij; exact hc
      · by_contra hlt; push_neg at hlt
        exact hij (eq_of_dist_lt_two_mul_radius hsub hdisj (by linarith [hσ i]) h2)
    rw [piecewiseOnBalls_of_forall_le_dist Bo B B0 (by linarith) hi]
    exact (h (mem_annulus.2 ⟨by linarith [hσ j], hx.2⟩)).symm

include hρ hσ hdisj in
theorem piecewiseOnBalls_eqOn_ball (j : J) : EqOn (piecewiseOnBalls x₀ ρ p σ Bo B B0) (B j) (ball (p j) (σ j)) :=
  fun _ hx => piecewiseOnBalls_of_dist_lt hρ hσ hsub hdisj Bo B B0 (mem_ball.1 hx)

omit hsub in
theorem piecewiseOnBalls_eqOn_of_le_dist : EqOn (piecewiseOnBalls x₀ ρ p σ Bo B B0) Bo {x | ρ ≤ dist x x₀} :=
  fun _ hx => piecewiseOnBalls_of_le_dist Bo B B0 hx

omit hsub in
theorem piecewiseOnBalls_eqOn_ball_diff_iUnion : EqOn (piecewiseOnBalls x₀ ρ p σ Bo B B0) B0 (ball x₀ ρ \ ⋃ j, closedBall (p j) (σ j)) := by
  intro x hx
  simp only [mem_diff, mem_ball, mem_iUnion, mem_closedBall, not_exists, not_le] at hx
  exact piecewiseOnBalls_of_forall_le_dist Bo B B0 hx.1 fun j => (hx.2 j).le

end
end PiecewisePotentialGluing
end MonopoleEquations
