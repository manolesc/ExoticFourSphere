import MonopoleEquations.BubbleTreeModels.DeformationComplex
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
import MonopoleEquations.GaugeRepresentations.SummandIrreducibility
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace SignFiniteness
open ActionKernel

theorem setOf_isSign_finite : {e : ℝ | IsSign e}.Finite :=
  (Set.toFinite ({1, -1} : Set ℝ)).subset fun e he => by
    rcases he with h | h <;> simp [h]

theorem finite_of_forall_mem_eq_of_isSign {A : Type} (f : ℝ → ℝ → A) {T : Set A}
    (h : ∀ g ∈ T, ∃ e₁ e₂ : ℝ, IsSign e₁ ∧ IsSign e₂ ∧ g = f e₁ e₂) : T.Finite := by
  refine ((setOf_isSign_finite.prod setOf_isSign_finite).image fun p : ℝ × ℝ => f p.1 p.2).subset fun g hg => ?_
  obtain ⟨e₁, e₂, h1, h2, rfl⟩ := h g hg
  exact ⟨(e₁, e₂), ⟨h1, h2⟩, rfl⟩

end SignFiniteness
end MonopoleEquations
