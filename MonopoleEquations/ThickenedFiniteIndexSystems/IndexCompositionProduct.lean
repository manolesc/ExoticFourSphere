import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteRankInvertibleIndex
noncomputable section
namespace MonopoleEquations
namespace FiniteIndexOperatorAlgebra
open Function

variable {E F G E' F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']

theorem isFiniteIndex_comp_and_index_comp [CompleteSpace E] [CompleteSpace F] [CompleteSpace G] (hFP : FiniteIndexParametrixCriterion)
    (T : E →L[ℝ] F) (S : F →L[ℝ] G) (hT : IsFiniteIndex T) (hS : IsFiniteIndex S) :
    IsFiniteIndex (S ∘L T) ∧ index (S ∘L T) = index S + index T := by
  obtain ⟨T', h1, h2, -⟩ := (hFP E F T).1 hT
  obtain ⟨S', h3, h4, -⟩ := (hFP F G S).1 hS
  refine ⟨(hFP E G (S ∘L T)).2 (T' ∘L S') (T' ∘L S') ?_ ?_, ?_⟩
  · have he : (T' ∘L S') ∘L (S ∘L T) - 1 = T' ∘L ((S' ∘L S - 1) ∘L T) + (T' ∘L T - 1) := by
      ext x; simp
    rw [he]
    exact isCompactOperator_of_isFiniteRank _ (isFiniteRank_add _ _ (isFiniteRank_comp_of_isFiniteRank_right _ _ (isFiniteRank_comp_of_isFiniteRank_left _ _ h3)) h1)
  · have he : (S ∘L T) ∘L (T' ∘L S') - 1 = S ∘L ((T ∘L T' - 1) ∘L S') + (S ∘L S' - 1) := by
      ext x; simp
    rw [he]
    exact isCompactOperator_of_isFiniteRank _ (isFiniteRank_add _ _ (isFiniteRank_comp_of_isFiniteRank_right _ _ (isFiniteRank_comp_of_isFiniteRank_left _ _ h2)) h4)
  · have := hT.finiteDimensional_ker; have := hT.finiteDimensional_cokernel; have := hS.finiteDimensional_ker; have := hS.finiteDimensional_cokernel
    rw [index_eq_linearMap_index, index_eq_linearMap_index, index_eq_linearMap_index]
    exact LinearMap.index_comp (f := (T : E →ₗ[ℝ] F)) (S : F →ₗ[ℝ] G)

def submoduleProdEquiv {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (p : Submodule ℝ A) (q : Submodule ℝ B) : (p.prod q) ≃ₗ[ℝ] p × q where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun y := ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

def quotientProdEquiv {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    (p : Submodule ℝ A) (q : Submodule ℝ B) : ((A × B) ⧸ p.prod q) ≃ₗ[ℝ] (A ⧸ p) × (B ⧸ q) :=
  (Submodule.quotEquivOfEq _ _ (by rw [LinearMap.ker_prodMap, Submodule.ker_mkQ, Submodule.ker_mkQ])).trans
    ((p.mkQ.prodMap q.mkQ).quotKerEquivOfSurjective
      (Function.Surjective.prodMap p.mkQ_surjective q.mkQ_surjective))

theorem isFiniteIndex_prodMap_and_index_prodMap (T : E →L[ℝ] F) (S : E' →L[ℝ] F') (hT : IsFiniteIndex T) (hS : IsFiniteIndex S) :
    IsFiniteIndex (T.prodMap S) ∧ index (T.prodMap S) = index T + index S := by
  have := hT.finiteDimensional_ker; have := hT.finiteDimensional_cokernel; have := hS.finiteDimensional_ker; have := hS.finiteDimensional_cokernel
  have hk : (T.prodMap S).ker = T.ker.prod S.ker := LinearMap.ker_prodMap (T : E →ₗ[ℝ] F) (S : E' →ₗ[ℝ] F')
  have hr : (T.prodMap S).range = T.range.prod S.range :=
    LinearMap.range_prodMap (T : E →ₗ[ℝ] F) (S : E' →ₗ[ℝ] F')
  have ek : (T.prodMap S).ker ≃ₗ[ℝ] T.ker × S.ker := (LinearEquiv.ofEq _ _ hk).trans (submoduleProdEquiv _ _)
  have eq : ((F × F') ⧸ (T.prodMap S).range) ≃ₗ[ℝ] (F ⧸ T.range) × (F' ⧸ S.range) :=
    (Submodule.quotEquivOfEq _ _ hr).trans (quotientProdEquiv _ _)
  refine ⟨⟨ek.symm.finiteDimensional, ?_, eq.symm.finiteDimensional⟩, ?_⟩
  · rw [hr, Submodule.prod_coe]
    exact hT.isClosed_range.prod hS.isClosed_range
  · unfold index
    rw [ek.finrank_eq, eq.finrank_eq, Module.finrank_prod, Module.finrank_prod]
    push_cast; ring

theorem isFiniteIndex_zero_and_index_zero (m n : ℕ) : IsFiniteIndex (0 : RealCoordinateSpace m →L[ℝ] RealCoordinateSpace n) ∧ index (0 : RealCoordinateSpace m →L[ℝ] RealCoordinateSpace n) = m - n := by
  refine ⟨⟨inferInstance, Submodule.closed_of_finiteDimensional _, inferInstance⟩, ?_⟩
  rw [index_eq_linearMap_index, ContinuousLinearMap.toLinearMap_zero, LinearMap.index_zero, finrank_euclideanSpace_fin,
    finrank_euclideanSpace_fin]

theorem isFiniteIndex_stabilization_and_index_stabilization (T : E →L[ℝ] F) (hT : IsFiniteIndex T) (m n : ℕ) :
    IsFiniteIndex (stabilization T m n) ∧ index (stabilization T m n) = index T + m - n := by
  obtain ⟨h1, h2⟩ := isFiniteIndex_prodMap_and_index_prodMap T (0 : RealCoordinateSpace m →L[ℝ] RealCoordinateSpace n) hT (isFiniteIndex_zero_and_index_zero m n).1
  refine ⟨h1, ?_⟩
  unfold stabilization
  rw [h2, (isFiniteIndex_zero_and_index_zero m n).2]; ring

end FiniteIndexOperatorAlgebra
end MonopoleEquations
