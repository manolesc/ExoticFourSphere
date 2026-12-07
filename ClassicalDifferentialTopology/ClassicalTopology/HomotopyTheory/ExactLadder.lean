import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Logic.Function.Basic

namespace ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy

theorem bijective_of_exact_ladder {P₁ PA PY H₁ HA HY : Type*} [Group PA] [Group PY] [AddGroup HA] [AddGroup HY]
    (d : P₁ → PA) (i : PA → PY) (d' : H₁ → HA) (i' : HA → HY) (h₁ : P₁ → H₁) (hA : PA → HA)
    (hY : PY → HY)
    (hA_mul : ∀ a b, hA (a * b) = hA a + hA b) (hY_mul : ∀ a b, hY (a * b) = hY a + hY b)
(cxP : ∀ r, i (d r) = 1) (surjP : Function.Surjective i)
    (exH : ∀ c, i' c = 0 → ∃ s, d' s = c) (surjH : Function.Surjective i')
    (sq1 : ∀ r, hA (d r) = d' (h₁ r)) (sq2 : ∀ a, hY (i a) = i' (hA a))
    (h₁s : Function.Surjective h₁) (hAb : Function.Bijective hA) :
    Function.Bijective hY := by
  have hY_one : hY 1 = 0 := by
    have := hY_mul 1 1; rw [mul_one] at this
    have h2 : hY 1 + hY 1 - hY 1 = hY 1 - hY 1 := by rw [← this]
    simpa using h2
  have hY_inv : ∀ a, hY a⁻¹ = -hY a := fun a => by
    have := hY_mul a a⁻¹; rw [mul_inv_cancel, hY_one] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  constructor
  · have key : ∀ y, hY y = 0 → y = 1 := by
      intro y hy
      obtain ⟨a, rfl⟩ := surjP y
      have : i' (hA a) = 0 := by rw [← sq2]; exact hy
      obtain ⟨s, hs⟩ := exH _ this
      obtain ⟨r, rfl⟩ := h₁s s
      rw [← sq1] at hs
      have har : a = d r := (hAb.1 hs).symm
      rw [har, cxP]
    intro y₁ y₂ h
    have : hY (y₁ * y₂⁻¹) = 0 := by rw [hY_mul, hY_inv, h, add_neg_cancel]
    have := key _ this
    rw [mul_inv_eq_one] at this
    exact this
  · intro w
    obtain ⟨c, rfl⟩ := surjH w
    obtain ⟨a, rfl⟩ := hAb.2 c
    exact ⟨i a, sq2 a⟩

end ClassicalDifferentialTopology.ClassicalTopology.CellularHomotopy
