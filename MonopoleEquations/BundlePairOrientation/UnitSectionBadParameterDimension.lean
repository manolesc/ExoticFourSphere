import Mathlib
open scoped ContDiff Topology
noncomputable section
namespace MonopoleEquations.UnitSectionBadParameters

theorem dimH_image_le_finrank {D T : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup T] [NormedSpace ℝ T] {F : D → T} {Ω : Set D}
    (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω) : dimH (F '' Ω) ≤ Module.finrank ℝ D := by
  calc dimH (F '' Ω) ≤ dimH Ω := dimH_image_le_of_locally_lipschitzOn fun x hx => by
        obtain ⟨C, t, ht, hl⟩ := (hF.contDiffAt (hΩ.mem_nhds hx)).exists_lipschitzOnWith
        exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hl⟩
    _ ≤ dimH (Set.univ : Set D) := dimH_mono (Set.subset_univ _)
    _ = _ := Real.dimH_univ_eq_finrank D

abbrev ChartVectorPairs (n : ℕ) := Fin n → (Fin 3 → ℝ) × (Fin 3 → ℝ)

abbrev ChartPointWithOtherPairs (n : ℕ) (a : Fin n) := EuclideanSpace ℝ (Fin 4) × ({c // c ≠ a} → (Fin 3 → ℝ) × (Fin 3 → ℝ))

theorem finrank_chartVectorPairs (n : ℕ) : Module.finrank ℝ (ChartVectorPairs n) = n * 6 := by
  rw [Module.finrank_pi_fintype]
  simp [Module.finrank_prod]

theorem finrank_chartPointWithOtherPairs (n : ℕ) (a : Fin n) : Module.finrank ℝ (ChartPointWithOtherPairs n a) = 4 + (n - 1) * 6 := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype]
  simp [Module.finrank_prod, Fintype.card_subtype_compl]

theorem exists_chartVectorPairs_not_mem_image (n : ℕ) (Ω : ∀ a, Set (ChartPointWithOtherPairs n a)) (F : ∀ a, ChartPointWithOtherPairs n a → ChartVectorPairs n)
    (hΩ : ∀ a, IsOpen (Ω a)) (hF : ∀ a, ContDiffOn ℝ 1 (F a) (Ω a)) :
    ∃ ε : ChartVectorPairs n, ∀ a, ε ∉ F a '' Ω a := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    exact ⟨0, fun a => a.elim0⟩
  have hlt : dimH (⋃ a, F a '' Ω a) < Module.finrank ℝ (ChartVectorPairs n) := by
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (b := ((4 + (n - 1) * 6 : ℕ) : ENNReal))
      (iSup_le fun a => (dimH_image_le_finrank (hΩ a) (hF a)).trans ?_) ?_
    · exact le_of_eq (congrArg _ (finrank_chartPointWithOtherPairs n a))
    · rw [finrank_chartVectorPairs]
      exact_mod_cast (by omega : 4 + (n - 1) * 6 < n * 6)
  obtain ⟨ε, hε⟩ := (dense_compl_of_dimH_lt_finrank hlt).nonempty
  exact ⟨ε, fun a h => hε (Set.mem_iUnion.2 ⟨a, h⟩)⟩

end MonopoleEquations.UnitSectionBadParameters
