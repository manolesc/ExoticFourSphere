import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
noncomputable section
namespace MonopoleEquations
namespace FiniteIndexOperatorAlgebra
open Function

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem index_eq_linearMap_index (T : E →L[ℝ] F) : index T = (T : E →ₗ[ℝ] F).index := rfl

theorem isFiniteRank_comp_of_isFiniteRank_right (A : F →L[ℝ] G) (K : E →L[ℝ] F) (h : IsFiniteRank K) : IsFiniteRank (A ∘L K) := by
  unfold IsFiniteRank at *
  show FiniteDimensional ℝ (LinearMap.range ((A : F →ₗ[ℝ] G) ∘ₗ (K : E →ₗ[ℝ] F)))
  rw [LinearMap.range_comp]
  infer_instance

theorem isFiniteRank_comp_of_isFiniteRank_left (K : F →L[ℝ] G) (A : E →L[ℝ] F) (h : IsFiniteRank K) : IsFiniteRank (K ∘L A) := by
  unfold IsFiniteRank at *
  exact Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range (A : E →ₗ[ℝ] F) (K : F →ₗ[ℝ] G))

theorem isFiniteRank_add (K K' : E →L[ℝ] F) (h : IsFiniteRank K) (h' : IsFiniteRank K') : IsFiniteRank (K + K') := by
  unfold IsFiniteRank at *
  have : (K + K').range ≤ K.range ⊔ K'.range := by
    rintro _ ⟨x, rfl⟩
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩
  exact Submodule.finiteDimensional_of_le this

theorem isCompactOperator_of_isFiniteRank (K : E →L[ℝ] F) (h : IsFiniteRank K) : IsCompactOperator K := by
  unfold IsFiniteRank at h
  let K' : E →L[ℝ] K.range := K.codRestrict K.range (fun x => ⟨x, rfl⟩)
  have hK' : IsCompactOperator K' := isCompactOperator_of_locallyCompactSpace_dom K'
  have := hK'.continuous_comp continuous_subtype_val
  exact this

theorem isFiniteIndex_and_index_eq_zero_of_bijective (T : E →L[ℝ] F) (hk : T.ker = ⊥) (hr : T.range = ⊤) : IsFiniteIndex T ∧ index T = 0 := by
  have h1 : FiniteDimensional ℝ T.ker := by rw [hk]; infer_instance
  have hs : Subsingleton (F ⧸ T.range) := Submodule.Quotient.subsingleton_iff.mpr hr
  have h2 : FiniteDimensional ℝ (F ⧸ T.range) := inferInstance
  refine ⟨⟨h1, ?_, h2⟩, ?_⟩
  · rw [hr]; exact isClosed_univ
  · unfold index
    rw [Module.finrank_zero_of_subsingleton (M := F ⧸ T.range), hk, finrank_bot]
    simp

theorem isFiniteIndex_and_index_eq_zero_of_isInvertible (T : E →L[ℝ] F) (h : T.IsInvertible) : IsFiniteIndex T ∧ index T = 0 := by
  obtain ⟨A, rfl⟩ := h
  exact isFiniteIndex_and_index_eq_zero_of_bijective _ (LinearMap.ker_eq_bot.mpr A.injective) (LinearMap.range_eq_top.mpr A.surjective)

theorem isInvertible_of_injective_of_surjective [CompleteSpace E] [CompleteSpace F] (T : E →L[ℝ] F) (hk : T.ker = ⊥)
    (hr : T.range = ⊤) : T.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective T hk hr, by ext x; simp⟩

theorem isInvertible_of_index_eq_zero_of_injective_or_surjective [CompleteSpace E] [CompleteSpace F] (T : E →L[ℝ] F) (hT : IsFiniteIndex T) (h0 : index T = 0)
    (h : T.ker = ⊥ ∨ T.range = ⊤) : T.IsInvertible := by
  have := hT.finiteDimensional_ker; have := hT.finiteDimensional_cokernel
  unfold index at h0
  rcases h with hk | hr
  · refine isInvertible_of_injective_of_surjective T hk ?_
    have h3 : Module.finrank ℝ (F ⧸ T.range) = 0 := by
      rw [hk, finrank_bot] at h0; omega
    exact Submodule.Quotient.subsingleton_iff.mp (Module.finrank_zero_iff.mp h3)
  · refine isInvertible_of_injective_of_surjective T ?_ hr
    have hs : Subsingleton (F ⧸ T.range) := Submodule.Quotient.subsingleton_iff.mpr hr
    have h3 : Module.finrank ℝ T.ker = 0 := by
      rw [Module.finrank_zero_of_subsingleton (M := F ⧸ T.range)] at h0; omega
    exact Submodule.finrank_eq_zero.mp h3

end FiniteIndexOperatorAlgebra
end MonopoleEquations
