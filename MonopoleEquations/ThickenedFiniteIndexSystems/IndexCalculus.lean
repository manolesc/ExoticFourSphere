import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteRankInvertiblePerturbation
import MonopoleEquations.ThickenedFiniteIndexSystems.IndexCompositionProduct
noncomputable section
namespace MonopoleEquations

theorem indexCalculus [Fact FiniteIndexParametrixCriterion] : IndexCalculus := by
  intro E _ _ _ F _ _ _ T
  refine ⟨FiniteIndexOperatorAlgebra.isFiniteIndex_and_index_eq_zero_of_isInvertible T, FiniteIndexOperatorAlgebra.isInvertible_of_index_eq_zero_of_injective_or_surjective T, FiniteIndexOperatorAlgebra.exists_isFiniteRank_isInvertible_add T, FiniteIndexOperatorAlgebra.isFiniteIndex_stabilization_and_index_stabilization T, ?_, ?_⟩
  · intro G _ _ _ S hT hS
    exact FiniteIndexOperatorAlgebra.isFiniteIndex_comp_and_index_comp (Fact.out : FiniteIndexParametrixCriterion) T S hT hS
  · intro E' _ _ _ F' _ _ _ S hT hS
    exact FiniteIndexOperatorAlgebra.isFiniteIndex_prodMap_and_index_prodMap T S hT hS

instance instFactIndexCalculus [Fact FiniteIndexParametrixCriterion] : Fact IndexCalculus := ⟨indexCalculus⟩

end MonopoleEquations
