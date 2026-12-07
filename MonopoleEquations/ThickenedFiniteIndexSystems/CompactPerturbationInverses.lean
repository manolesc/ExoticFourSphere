import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace RelativeSignAlgebra
open ContinuousLinearMap

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

section
variable [Fact ApproximableIsClosedIdeal]

lemma isFiniteRankLimit_of_isFiniteRank {K : E →L[ℝ] F} (h : IsFiniteRank K) : IsFiniteRankLimit K :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).1 K h

lemma isFiniteRankLimit_add {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.1 K K' h h'

lemma isFiniteRankLimit_smul (c : ℝ) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (c • K) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.1 c K h

lemma isFiniteRankLimit_sub {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K - K') := by
  have := isFiniteRankLimit_add h (isFiniteRankLimit_smul (-1) h')
  simpa [sub_eq_add_neg] using this

lemma isFiniteRankLimit_clm_comp (S : F →L[ℝ] G) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (S ∘L K) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.1 K S h

lemma isFiniteRankLimit_comp_clm {K : F →L[ℝ] G} (S : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (K ∘L S) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.2.1 K S h

lemma isFiniteRankLimit_of_finiteDimensional_domain [FiniteDimensional ℝ E] (K : E →L[ℝ] F) : IsFiniteRankLimit K :=
  isFiniteRankLimit_of_isFiniteRank (((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.2.2.2.2.2.2 K (Or.inl inferInstance))

end

lemma one_eq_id : (1 : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := rfl

lemma inverse_comp_self {S : E →L[ℝ] F} (hS : S.IsInvertible) : S.inverse ∘L S = 1 :=
  hS.inverse_comp_self

lemma inverse_inverse_comp {S T : E →L[ℝ] F} (hS : S.IsInvertible) (hT : T.IsInvertible) :
    (S.inverse ∘L T).inverse = T.inverse ∘L S := by
  refine inverse_eq ?_ ?_ <;> ext x <;>
    simp [hT.self_apply_inverse, hS.inverse_apply_self, hS.self_apply_inverse,
      hT.inverse_apply_self]

lemma inverse_one : (1 : E →L[ℝ] E).inverse = 1 := ContinuousLinearMap.inverse_id

lemma inverse_prodMap {E1 F1 E2 F2 : Type} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
    [NormedAddCommGroup F1] [NormedSpace ℝ F1] [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    [NormedAddCommGroup F2] [NormedSpace ℝ F2] {S : E1 →L[ℝ] F1} {S' : E2 →L[ℝ] F2} (hS : S.IsInvertible) (hS' : S'.IsInvertible) :
    (S.prodMap S').inverse = S.inverse.prodMap S'.inverse := by
  refine inverse_eq ?_ ?_ <;> ext x <;>
    simp [hS.self_apply_inverse, hS.inverse_apply_self, hS'.self_apply_inverse,
      hS'.inverse_apply_self]

lemma isInvertible_prodMap {E1 F1 E2 F2 : Type} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
    [NormedAddCommGroup F1] [NormedSpace ℝ F1] [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    [NormedAddCommGroup F2] [NormedSpace ℝ F2] {S : E1 →L[ℝ] F1} {S' : E2 →L[ℝ] F2} (hS : S.IsInvertible)
    (hS' : S'.IsInvertible) : (S.prodMap S').IsInvertible := by
  refine IsInvertible.of_inverse (g := S.inverse.prodMap S'.inverse) ?_ ?_ <;> ext x <;>
    simp [hS.self_apply_inverse, hS.inverse_apply_self, hS'.self_apply_inverse,
      hS'.inverse_apply_self]

lemma inverse_comp_sub_one {S T : E →L[ℝ] F} (hS : S.IsInvertible) :
    S.inverse ∘L T - 1 = S.inverse ∘L (T - S) := by
  rw [comp_sub, inverse_comp_self hS]

lemma inverse_comp_mem_invertibleCompactPerturbations [Fact ApproximableIsClosedIdeal] {S T : E →L[ℝ] F} (hS : S.IsInvertible) (hT : T.IsInvertible)
    (h : IsFiniteRankLimit (T - S)) : S.inverse ∘L T ∈ invertibleCompactPerturbations E :=
  ⟨hS.inverse.comp hT, by rw [inverse_comp_sub_one hS]; exact isFiniteRankLimit_clm_comp _ h⟩

lemma compactPerturbationSign_eq_one_or_neg_one (T : E →L[ℝ] E) : compactPerturbationSign T = 1 ∨ compactPerturbationSign T = -1 := by
  unfold compactPerturbationSign; split_ifs <;> simp

end RelativeSignAlgebra
end MonopoleEquations
