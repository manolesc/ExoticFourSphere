import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

namespace ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ParametricTransversality

variable {R : Type*} [CommRing R] {X Y W T T' : Type*}
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup W] [Module R W]
  [AddCommGroup T] [Module R T] [AddCommGroup T'] [Module R T']

def incidenceMap (A : X →ₗ[R] T) (B : Y →ₗ[R] T) (C : W →ₗ[R] T) : X × Y × W →ₗ[R] T :=
  A.comp (LinearMap.fst R X (Y × W)) + C.comp ((LinearMap.snd R Y W).comp (LinearMap.snd R X (Y × W)))
    - B.comp ((LinearMap.fst R Y W).comp (LinearMap.snd R X (Y × W)))

@[simp] theorem incidenceMap_apply (A : X →ₗ[R] T) (B : Y →ₗ[R] T) (C : W →ₗ[R] T) (v : X × Y × W) :
    incidenceMap A B C v = A v.1 + C v.2.2 - B v.2.1 := rfl

theorem sup_range_eq_top_of_surjective (A : X →ₗ[R] T) (B : Y →ₗ[R] T) (C : W →ₗ[R] T)
    (hC : Function.Surjective C) (hπ : ∀ w : W, ∃ (x : X) (y : Y), A x + C w = B y) :
    LinearMap.range A ⊔ LinearMap.range B = ⊤ := by
  rw [eq_top_iff]
  intro t _
  obtain ⟨w, rfl⟩ := hC t
  obtain ⟨x, y, h⟩ := hπ w
  have : C w = B y - A x := by rw [← h]; abel
  rw [this]
  exact Submodule.sub_mem _ (Submodule.mem_sup_right ⟨y, rfl⟩) (Submodule.mem_sup_left ⟨x, rfl⟩)

end ClassicalDifferentialTopology.ClassicalTopology.DifferentialTopology.ParametricTransversality
