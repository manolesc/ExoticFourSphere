import MonopoleEquations.NeckMetricEstimates.UniformDerivBoundsCompositionInduction
import Mathlib.Geometry.Manifold.PartitionOfUnity
open scoped RealInnerProductSpace ContDiff Topology Manifold
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace UniformDerivBoundsComposition

variable {ι E A B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A]
  [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]

def HasBoundedIteratedFDeriv (G : A → B) : Prop := ContDiff ℝ ∞ G ∧ ∀ j : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j G x‖ ≤ C

theorem hasBoundedIteratedFDeriv_of_hasCompactSupport {G : A → B} (hG : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) : HasBoundedIteratedFDeriv G :=
  ⟨hG, fun j => (hG.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
    (hc.iteratedFDeriv j)⟩

theorem hasBoundedIteratedFDeriv_fderiv {G : A → B} (hG : HasBoundedIteratedFDeriv G) : HasBoundedIteratedFDeriv (fderiv ℝ G) :=
  ⟨hG.1.fderiv_right (by simp), fun j => by
    obtain ⟨C, hC⟩ := hG.2 (j + 1)
    exact ⟨C, fun x => by rw [norm_iteratedFDeriv_fderiv]; exact hC x⟩⟩

theorem exists_bound_norm_iteratedFDeriv_le {G : A → B} (hG : HasBoundedIteratedFDeriv G) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ x, ∀ j ≤ k, ‖iteratedFDeriv ℝ j G x‖ ≤ C := by
  induction k with
  | zero =>
    obtain ⟨C, hC⟩ := hG.2 0
    refine ⟨max C 0, le_max_right _ _, fun x j hj => ?_⟩
    obtain rfl := Nat.le_zero.mp hj
    exact (hC x).trans (le_max_left _ _)
  | succ m ih =>
    obtain ⟨C, hC0, hC⟩ := ih
    obtain ⟨D, hD⟩ := hG.2 (m + 1)
    refine ⟨max C D, hC0.trans (le_max_left _ _), fun x j hj => ?_⟩
    rcases Nat.le_succ_iff.mp hj with h | h
    · exact (hC x j h).trans (le_max_left _ _)
    · subst h; exact (hD x).trans (le_max_right _ _)

theorem hasUniformDerivBounds_const_univ {G : A → B} (hG : HasBoundedIteratedFDeriv G) (k : ℕ) :
    HasUniformDerivBounds k (fun _ : ι => (univ : Set A)) 1 (fun _ => G) := by
  obtain ⟨C, hC0, hC⟩ := exists_bound_norm_iteratedFDeriv_le hG k
  exact ⟨fun _ _ _ => Eventually.of_forall fun _ => hG.1.contDiffAt, C, hC0,
    fun _ x _ j hj => by simpa using hC x j hj⟩

theorem hasUniformDerivBounds_comp_left [Fact UniformDerivBoundsClosedUnderAlgebra] {G : A → B} (hG : HasBoundedIteratedFDeriv G) (k : ℕ) {S : ι → Set E} {g : ι → E → A}
    (hg : HasUniformDerivBounds k S 1 g) : HasUniformDerivBounds k S 1 fun i => G ∘ g i := by
  cases k with
  | zero =>
    exact hasUniformDerivBounds_zero_comp (S' := fun _ => univ) (F := fun _ => G) (hasUniformDerivBounds_const_univ hG 0) (fun _ _ _ => mem_univ _) hg.1
  | succ m =>
    exact hasUniformDerivBounds_succ_comp S m 1 (fun _ => univ) (fun _ => G) g (hasUniformDerivBounds_const_univ hG (m + 1)) (fun _ _ _ => mem_univ _)
      hg.1 ((hasUniformDerivBounds_succ_iff m S 1 g).1 hg).2

theorem exists_norm_sub_le_mul_norm_sub {G : A → B} (hG : HasBoundedIteratedFDeriv G) : ∃ L, 0 ≤ L ∧ ∀ a b, ‖G a - G b‖ ≤ L * ‖a - b‖ := by
  obtain ⟨C, hC⟩ := hG.2 1
  refine ⟨max C 0, le_max_right _ _, fun a b => ?_⟩
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ) (fun x _ => hG.1.differentiable (by simp) x)
    (fun x _ => ?_) convex_univ (mem_univ b) (mem_univ a)
  have h1 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := G) (x := x) (n := 0)
  rw [norm_iteratedFDeriv_zero] at h1
  rw [h1]; exact (hC x).trans (le_max_left _ _)

theorem hasUniformDerivBounds_zero_comp_sub {G : A → B} (hG : HasBoundedIteratedFDeriv G) {S : ι → Set E} {w : ι → ℝ} {g g' : ι → E → A}
    (hg : HasUniformDerivBounds 0 S 1 g) (hg' : HasUniformDerivBounds 0 S 1 g') (hd : HasUniformDerivBounds 0 S w fun i x => g i x - g' i x) :
    HasUniformDerivBounds 0 S w fun i x => G (g i x) - G (g' i x) := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_sub_le_mul_norm_sub hG
  obtain ⟨-, C, hC0, hC⟩ := hd
  refine ⟨fun i x hx => ?_, L * C, mul_nonneg hL0 hC0, fun i x hx j hj => ?_⟩
  · filter_upwards [hg.1 i x hx, hg'.1 i x hx] with y h1 h2
    exact (hG.1.contDiffAt.comp y h1).sub (hG.1.contDiffAt.comp y h2)
  · obtain rfl := Nat.le_zero.mp hj
    have := hC i x hx 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at this ⊢
    calc ‖G (g i x) - G (g' i x)‖ ≤ L * ‖g i x - g' i x‖ := hL _ _
      _ ≤ L * (C * w i) := mul_le_mul_of_nonneg_left this hL0
      _ = L * C * w i := by ring

end UniformDerivBoundsComposition
end MonopoleEquations
