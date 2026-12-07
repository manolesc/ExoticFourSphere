import MonopoleEquations.BubblingCompactness.LocalSolutionRestriction

open Metric Set

noncomputable section

namespace MonopoleEquations
namespace LocalSolutionJetBounds

theorem finite_inter_of_isolated {U Z K : Set RealFourSpace} (h1 : ∀ x ∈ U, ∃ ρ > 0, ball x ρ ⊆ U ∧ ball x ρ ∩ Z ⊆ {x})
    (hKU : K ⊆ U) (hK : IsCompact K) : (K ∩ Z).Finite := by
  classical
  choose! ρ hρ _ hZ using h1
  obtain ⟨t, htK, hcov⟩ := hK.elim_nhds_subcover (fun x => ball x (ρ x))
    (fun x hx => ball_mem_nhds x (hρ x (hKU hx)))
  refine t.finite_toSet.subset ?_
  rintro y ⟨hyK, hyZ⟩
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcov hyK)
  have := hZ x (hKU (htK x hxt)) ⟨hyx, hyZ⟩
  rw [mem_singleton_iff] at this
  subst this
  exact hxt

end LocalSolutionJetBounds
end MonopoleEquations
