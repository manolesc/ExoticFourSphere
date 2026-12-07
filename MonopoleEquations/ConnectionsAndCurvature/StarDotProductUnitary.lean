import MonopoleEquations.ConnectionsAndCurvature.SquarePartitionOfUnity
open scoped ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CocycleTrivialization

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [StarModule ℝ R]
  {ι : Type} [Fintype ι]

def starDotProduct (s t : ι → R) : R := ∑ a, star (s a) * t a

def mulVec (m : ι → ι → R) (s : ι → R) : ι → R := fun a => ∑ b, m a b * s b

theorem star_starDotProduct (s t : ι → R) : star (starDotProduct s t) = starDotProduct t s := by
  simp [starDotProduct, star_sum, star_mul, star_star]

theorem starDotProduct_mul_right (s t : ι → R) (r : R) : starDotProduct s (fun a => t a * r) = starDotProduct s t * r := by
  simp [starDotProduct, Finset.sum_mul, mul_assoc]

theorem mulVec_eq_mul_starDotProduct {e : ι → R} {m : ι → ι → R} (hm : ∀ a b, m a b = e a * star (e b)) (s : ι → R) :
    mulVec m s = fun a => e a * starDotProduct e s := by
  funext a
  simp [mulVec, starDotProduct, hm, Finset.mul_sum, mul_assoc]

theorem mulVec_mulVec_eq_of_starDotProduct_self_eq_one {e : ι → R} {m : ι → ι → R} (hm : ∀ a b, m a b = e a * star (e b))
    (he : starDotProduct e e = 1) (s : ι → R) : mulVec m (mulVec m s) = mulVec m s := by
  rw [mulVec_eq_mul_starDotProduct hm (mulVec m s), mulVec_eq_mul_starDotProduct hm s, starDotProduct_mul_right, he, one_mul]

theorem starDotProduct_mulVec_eq_starDotProduct_mulVec {e : ι → R} {m : ι → ι → R} (hm : ∀ a b, m a b = e a * star (e b))
    (s t : ι → R) : starDotProduct (mulVec m s) t = starDotProduct s (mulVec m t) := by
  rw [mulVec_eq_mul_starDotProduct hm s, mulVec_eq_mul_starDotProduct hm t, starDotProduct_mul_right]
  have key : ∀ r : R, starDotProduct (fun a => e a * r) t = star r * starDotProduct e t := by
    intro r; simp only [starDotProduct, star_mul, Finset.mul_sum, mul_assoc]
  rw [key, star_starDotProduct]

theorem mem_unitary_of_star_mul_self_eq_one [FiniteDimensional ℝ R] {h : R} (hh : star h * h = 1) : h ∈ unitary R := by
  refine Unitary.mem_iff.2 ⟨hh, ?_⟩
  have hinj : Function.Injective (LinearMap.mulLeft ℝ h) := by
    intro x y hxy
    have : star h * (h * x) = star h * (h * y) := by
      simpa [LinearMap.mulLeft_apply] using congrArg (fun w => star h * w) hxy
    simpa [← mul_assoc, hh] using this
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.1 hinj) 1
  simp only [LinearMap.mulLeft_apply] at hx
  have : star h = x := by
    calc star h = star h * (h * x) := by rw [hx, mul_one]
      _ = x := by rw [← mul_assoc, hh, one_mul]
  rw [this, hx]
end

end CocycleTrivialization
end MonopoleEquations
