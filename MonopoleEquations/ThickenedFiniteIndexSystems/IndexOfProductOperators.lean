import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningAugmentation
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PerturbAndAugmentIndex

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

theorem isFiniteRank_zero : IsFiniteRank (0 : E →L[ℝ] F) := by
  unfold IsFiniteRank
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
  infer_instance

theorem isFiniteRankLimit_zero : IsFiniteRankLimit (0 : E →L[ℝ] F) := subset_closure isFiniteRank_zero

variable [Fact ApproximableIsClosedIdeal]

theorem isFiniteRankLimit_of_realCoordinateSpace {q : ℕ} (K : E →L[ℝ] RealCoordinateSpace q) : IsFiniteRankLimit K :=
  ((Fact.out : ApproximableIsClosedIdeal) E (RealCoordinateSpace q) ℝ).1 K
    (((Fact.out : ApproximableIsClosedIdeal) E (RealCoordinateSpace q) ℝ).2.2.2.2.2.2.2.2 K (Or.inr inferInstance))

theorem isFiniteRankLimit_add {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F ℝ).2.1 K K' h h'

theorem isFiniteRankLimit_comp_left (S : F →L[ℝ] G) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (S ∘L K) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.1 K S h

theorem isFiniteRankLimit_prod {K : E →L[ℝ] F} {K' : E →L[ℝ] G} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K.prod K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.2.2.1 K K' h h'

theorem isCompactOperator_of_isFiniteRankLimit {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsCompactOperator K :=
  ((Fact.out : ApproximableIsClosedIdeal) E F ℝ).2.2.2.2.2.2.2.1 K h

theorem isFiniteIndex_add_and_index_eq [Fact IndexStability] {T K : E →L[ℝ] F} (hT : IsFiniteIndex T) (hK : IsFiniteRankLimit K) :
    IsFiniteIndex (T + K) ∧ index (T + K) = index T :=
  ((Fact.out : IndexStability) E F T hT).2.1 K (isCompactOperator_of_isFiniteRankLimit hK)
end

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [Fact IndexCalculus]

theorem isFiniteIndex_equiv_comp_and_index_eq (e : F ≃L[ℝ] G) {T : E →L[ℝ] F} (hT : IsFiniteIndex T) :
    IsFiniteIndex ((e : F →L[ℝ] G) ∘L T) ∧ index ((e : F →L[ℝ] G) ∘L T) = index T := by
  have he := ((Fact.out : IndexCalculus) F G (e : F →L[ℝ] G)).1 ContinuousLinearMap.isInvertible_equiv
  have := ((Fact.out : IndexCalculus) E F T).2.2.2.2.1 G (e : F →L[ℝ] G) hT he.1
  exact ⟨this.1, by rw [this.2, he.2, zero_add]⟩

def equivProdZeroDim (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : E ≃L[ℝ] E × RealCoordinateSpace 0 :=
  ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.id ℝ E).prod 0)
    (ContinuousLinearMap.fst ℝ E (RealCoordinateSpace 0)) (fun _ => rfl)
    (fun p => by
      ext
      · rfl
      · exact (Fin.elim0 ‹_›))

theorem isFiniteIndex_prod_zero_and_index_eq {T : E →L[ℝ] F} (hT : IsFiniteIndex T) (q : ℕ) :
    IsFiniteIndex (T.prod (0 : E →L[ℝ] RealCoordinateSpace q)) ∧ index (T.prod (0 : E →L[ℝ] RealCoordinateSpace q)) = index T - q := by
  have hs := ((Fact.out : IndexCalculus) E F T).2.2.2.1 hT 0 q
  have hι := ((Fact.out : IndexCalculus) E (E × RealCoordinateSpace 0) (equivProdZeroDim E : E →L[ℝ] E × RealCoordinateSpace 0)).1
    ContinuousLinearMap.isInvertible_equiv
  have hc := ((Fact.out : IndexCalculus) E (E × RealCoordinateSpace 0) (equivProdZeroDim E : E →L[ℝ] E × RealCoordinateSpace 0)).2.2.2.2.1
    (F × RealCoordinateSpace q) (stabilization T 0 q) hι.1 hs.1
  have heq : T.prod (0 : E →L[ℝ] RealCoordinateSpace q) = stabilization T 0 q ∘L (equivProdZeroDim E : E →L[ℝ] E × RealCoordinateSpace 0) := by
    ext x <;> rfl
  rw [heq]
  refine ⟨hc.1, ?_⟩
  rw [hc.2, hs.2, hι.2]
  push_cast; ring

theorem isFiniteIndex_prod_and_index_eq [Fact ApproximableIsClosedIdeal] [Fact IndexStability] {T : E →L[ℝ] F} (hT : IsFiniteIndex T) {q : ℕ}
    (K : E →L[ℝ] RealCoordinateSpace q) : IsFiniteIndex (T.prod K) ∧ index (T.prod K) = index T - q := by
  have h0 := isFiniteIndex_prod_zero_and_index_eq hT q
  have hK : IsFiniteRankLimit ((0 : E →L[ℝ] F).prod K) := isFiniteRankLimit_prod isFiniteRankLimit_zero (isFiniteRankLimit_of_realCoordinateSpace K)
  have := isFiniteIndex_add_and_index_eq h0.1 hK
  have heq : T.prod K = T.prod (0 : E →L[ℝ] RealCoordinateSpace q) + (0 : E →L[ℝ] F).prod K := by
    ext x <;> simp
  rw [heq]
  exact ⟨this.1, by rw [this.2, h0.2]⟩
end

end PerturbAndAugmentIndex
end MonopoleEquations
