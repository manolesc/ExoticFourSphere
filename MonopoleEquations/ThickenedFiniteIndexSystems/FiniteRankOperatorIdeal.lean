import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace FiniteRankOperatorIdeal

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem isFiniteRank_of_forall_mem {K : E →L[ℝ] F} {V : Submodule ℝ F} [FiniteDimensional ℝ V]
    (h : ∀ x, K x ∈ V) : IsFiniteRank K := by
  have hle : K.range ≤ V := by
    rintro _ ⟨x, rfl⟩
    exact h x
  exact Submodule.finiteDimensional_of_le hle

theorem isFiniteRank_add {K K' : E →L[ℝ] F} (h : IsFiniteRank K) (h' : IsFiniteRank K') : IsFiniteRank (K + K') := by
  have : FiniteDimensional ℝ K.range := h
  have : FiniteDimensional ℝ K'.range := h'
  refine isFiniteRank_of_forall_mem (V := K.range ⊔ K'.range) fun x => ?_
  exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩

theorem isFiniteRank_smul (c : ℝ) {K : E →L[ℝ] F} (h : IsFiniteRank K) : IsFiniteRank (c • K) := by
  have : FiniteDimensional ℝ K.range := h
  refine isFiniteRank_of_forall_mem (V := K.range) fun x => ?_
  exact Submodule.smul_mem _ c ⟨x, rfl⟩

theorem isFiniteRank_comp_left {K : E →L[ℝ] F} (S : F →L[ℝ] G) (h : IsFiniteRank K) : IsFiniteRank (S ∘L K) := by
  have : FiniteDimensional ℝ K.range := h
  refine isFiniteRank_of_forall_mem (V := K.range.map (S : F →ₗ[ℝ] G)) fun x => ?_
  exact ⟨K x, ⟨x, rfl⟩, rfl⟩

theorem isFiniteRank_comp_right {K : F →L[ℝ] G} (S : E →L[ℝ] F) (h : IsFiniteRank K) : IsFiniteRank (K ∘L S) := by
  have : FiniteDimensional ℝ K.range := h
  refine isFiniteRank_of_forall_mem (V := K.range) fun x => ?_
  exact ⟨S x, rfl⟩

theorem isCompactOperator_of_isFiniteRank {K : E →L[ℝ] F} (h : IsFiniteRank K) : IsCompactOperator K := by
  have : FiniteDimensional ℝ K.range := h
  have : ProperSpace K.range := FiniteDimensional.proper ℝ _
  exact (isCompactOperator_of_locallyCompactSpace_dom K.rangeRestrict).clm_comp K.range.subtypeL

theorem isFiniteRankLimit_add {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  map_mem_closure₂ (f := fun A B : E →L[ℝ] F => A + B) continuous_add h h'
    fun _ ha _ hb => isFiniteRank_add ha hb

theorem isFiniteRankLimit_comp_left {K : E →L[ℝ] F} (S : F →L[ℝ] G) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (S ∘L K) :=
  map_mem_closure (f := fun A : E →L[ℝ] F => S ∘L A) (continuous_const.clm_comp continuous_id) h
    fun _ ha => isFiniteRank_comp_left S ha

end FiniteRankOperatorIdeal
open FiniteRankOperatorIdeal

theorem approximableIsClosedIdeal : ApproximableIsClosedIdeal := by
  intro E _ _ _ F _ _ _ G _ _ _
  refine ⟨fun K h => subset_closure h, fun K K' h h' => isFiniteRankLimit_add h h', ?_, isClosed_closure,
    fun K S h => isFiniteRankLimit_comp_left S h, ?_, ?_, ?_, ?_⟩
  · intro c K h
    exact map_mem_closure (f := fun A : E →L[ℝ] F => c • A) (continuous_const_smul c) h
      fun _ ha => isFiniteRank_smul c ha
  · intro K S h
    exact map_mem_closure (f := fun A : F →L[ℝ] G => A ∘L S)
      (continuous_id.clm_comp continuous_const) h fun _ ha => isFiniteRank_comp_right S ha
  · intro K K' h h'
    have e : K.prod K' = (ContinuousLinearMap.inl ℝ F G) ∘L K +
        (ContinuousLinearMap.inr ℝ F G) ∘L K' := by
      ext x <;> simp
    rw [e]
    exact isFiniteRankLimit_add (isFiniteRankLimit_comp_left _ h) (isFiniteRankLimit_comp_left _ h')
  · intro K h
    have hs : {S : E →L[ℝ] F | IsFiniteRank S} ⊆ {f : E →L[ℝ] F | IsCompactOperator f} :=
      fun _ ha => isCompactOperator_of_isFiniteRank ha
    exact closure_minimal hs isClosed_setOfPred_isCompactOperator h
  · rintro K (h | h)
    · exact LinearMap.finiteDimensional_range (K : E →ₗ[ℝ] F)
    · exact inferInstanceAs (FiniteDimensional ℝ K.range)

instance instFactApproximableIsClosedIdeal : Fact ApproximableIsClosedIdeal := ⟨approximableIsClosedIdeal⟩

end MonopoleEquations
