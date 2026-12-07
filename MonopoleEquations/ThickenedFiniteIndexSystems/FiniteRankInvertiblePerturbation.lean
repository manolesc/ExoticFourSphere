import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteRankInvertibleIndex
noncomputable section
namespace MonopoleEquations
namespace FiniteIndexOperatorAlgebra
open Function

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

theorem exists_isFiniteRank_isInvertible_add [CompleteSpace E] [CompleteSpace F] (T : E →L[ℝ] F) (hT : IsFiniteIndex T) (h0 : index T = 0) :
    ∃ K : E →L[ℝ] F, IsFiniteRank K ∧ (T + K).IsInvertible := by
  have := hT.finiteDimensional_ker; have := hT.finiteDimensional_cokernel
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional T.ker
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl T.range
  let eC : (F ⧸ T.range) ≃ₗ[ℝ] C := Submodule.quotientEquivOfIsCompl _ _ hC
  have : FiniteDimensional ℝ C := LinearEquiv.finiteDimensional eC
  have hdim : Module.finrank ℝ T.ker = Module.finrank ℝ C := by
    rw [← eC.finrank_eq]; unfold index at h0; omega
  let φ : T.ker ≃ₗ[ℝ] C := LinearEquiv.ofFinrankEq _ _ hdim
  let φL : T.ker →L[ℝ] C := LinearMap.toContinuousLinearMap (φ : T.ker →ₗ[ℝ] C)
  have hφL : ∀ k, φL k = φ k := fun _ => rfl
  let K : E →L[ℝ] F := C.subtypeL ∘L φL ∘L P
  have hK : ∀ x, K x = ((φ (P x) : C) : F) := fun _ => rfl
  have hPk : ∀ k : T.ker, P (k : E) = k := hP
  have hTP : ∀ x, T ((P x : T.ker) : E) = 0 := fun x => (P x).2
  refine ⟨K, ?_, ?_⟩
  · unfold IsFiniteRank
    have : K.range ≤ C := by rintro _ ⟨x, rfl⟩; exact (φL (P x)).2
    exact Submodule.finiteDimensional_of_le this
  · apply isInvertible_of_injective_of_surjective
    · rw [LinearMap.ker_eq_bot']
      intro x hx
      have hx' : T x + K x = 0 := hx
      have h1 : T x = 0 := by
        have hm1 : T x ∈ T.range := ⟨x, rfl⟩
        have hm2 : T x ∈ C := by
          have : T x = -K x := eq_neg_of_add_eq_zero_left hx'
          rw [this, hK]; exact C.neg_mem (φ (P x)).2
        exact (Submodule.disjoint_def.mp hC.disjoint) _ hm1 hm2
      have h2 : φ (P x) = 0 := by
        rw [h1, zero_add, hK] at hx'
        exact Subtype.ext hx'
      have h3 : P x = 0 := by simpa using h2
      have hxk : x ∈ T.ker := h1
      have := hPk ⟨x, hxk⟩
      rw [h3] at this
      have := congrArg Subtype.val this
      simpa using this.symm
    · rw [LinearMap.range_eq_top]
      intro y
      have hy : y ∈ T.range ⊔ C := by rw [hC.sup_eq_top]; trivial
      obtain ⟨r, ⟨x, rfl⟩, c, hc, hrc⟩ := Submodule.mem_sup.mp hy
      let k : T.ker := φ.symm ⟨c, hc⟩
      refine ⟨x - ((P x : T.ker) : E) + (k : E), ?_⟩
      have hPz : P (x - ((P x : T.ker) : E) + (k : E)) = k := by
        rw [map_add, map_sub, hPk, hPk]; simp
      show T (x - ((P x : T.ker) : E) + (k : E)) + K (x - ((P x : T.ker) : E) + (k : E)) = y
      rw [hK, hPz]
      have hk0 : T (k : E) = 0 := k.2
      simp only [k, map_add, map_sub, hTP, hk0, LinearEquiv.apply_symm_apply]
      simpa using hrc

end FiniteIndexOperatorAlgebra
end MonopoleEquations
