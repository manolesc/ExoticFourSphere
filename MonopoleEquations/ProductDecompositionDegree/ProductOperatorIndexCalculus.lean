import MonopoleEquations.ProductDecompositionDegree.OrientedDegreeHomotopyProperties
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace ProductDecompositionIndex
open ContinuousLinearMap

section
variable {E F E₂ F₂ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]

theorem isInvertible_of_bijective (T : E →L[ℝ] F) (h : Function.Bijective T) : T.IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr h.1) (LinearMap.range_eq_top.mpr h.2),
   ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

theorem apply_inverse_apply {T : E →L[ℝ] F} (h : T.IsInvertible) (y : F) : T (T.inverse y) = y := by
  obtain ⟨e, rfl⟩ := h
  rw [ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply y

theorem isFiniteRankLimit_of_finiteDimensional [Fact ApproximableIsClosedIdeal] (K : E →L[ℝ] F) (h : FiniteDimensional ℝ E ∨ FiniteDimensional ℝ F) :
    IsFiniteRankLimit K :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).1 K (((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.2.2.2.2.2.2 K h)

theorem isFiniteRankLimit_add [Fact ApproximableIsClosedIdeal] {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.1 K K' h h'

theorem isFiniteRankLimit_neg [Fact ApproximableIsClosedIdeal] {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (-K) := by
  have := ((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.1 (-1) K h
  simpa using this

theorem isFiniteRankLimit_clm_comp [Fact ApproximableIsClosedIdeal] {K : E →L[ℝ] F} (S : F →L[ℝ] F₂) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (S ∘L K) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F₂).2.2.2.2.1 K S h

theorem isFiniteRankLimit_comp_clm [Fact ApproximableIsClosedIdeal] {K : F →L[ℝ] F₂} (S : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (K ∘L S) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F₂).2.2.2.2.2.1 K S h

theorem isFiniteRankLimit_zero [Fact ApproximableIsClosedIdeal] : IsFiniteRankLimit (0 : E →L[ℝ] F) := by
  have h := isFiniteRankLimit_comp_clm (0 : E →L[ℝ] ℝ) (isFiniteRankLimit_of_finiteDimensional (0 : ℝ →L[ℝ] F) (Or.inl inferInstance))
  simpa using h

theorem isFiniteRankLimit_prod [Fact ApproximableIsClosedIdeal] {K : E →L[ℝ] F} {K' : E →L[ℝ] F₂} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') :
    IsFiniteRankLimit (K.prod K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F₂).2.2.2.2.2.2.1 K K' h h'

theorem isCompactOperator_of_isFiniteRankLimit [Fact ApproximableIsClosedIdeal] {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsCompactOperator K :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.2.2.2.2.2.1 K h

theorem isFiniteIndex_and_index_eq_zero_of_isInvertible [Fact IndexCalculus] {T : E →L[ℝ] F} (h : T.IsInvertible) : IsFiniteIndex T ∧ index T = 0 :=
  ((Fact.out : IndexCalculus) E F T).1 h

theorem isFiniteIndex_add_and_index_add_eq [Fact ApproximableIsClosedIdeal] [Fact IndexStability] {T K : E →L[ℝ] F} (hT : IsFiniteIndex T) (hK : IsFiniteRankLimit K) :
    IsFiniteIndex (T + K) ∧ index (T + K) = index T :=
  ((Fact.out : IndexStability) E F T hT).2.1 K (isCompactOperator_of_isFiniteRankLimit hK)

theorem isFiniteIndex_and_index_eq_zero_of_sub_isFiniteRankLimit [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] {S T : E →L[ℝ] F}
    (hS : S.IsInvertible) (h : IsFiniteRankLimit (T - S)) : IsFiniteIndex T ∧ index T = 0 := by
  have h0 := isFiniteIndex_and_index_eq_zero_of_isInvertible hS
  have := isFiniteIndex_add_and_index_add_eq h0.1 h
  rw [add_sub_cancel] at this
  exact ⟨this.1, this.2.trans h0.2⟩

theorem isFiniteIndex_comp_and_index_comp_eq_add [Fact IndexCalculus] {T : E →L[ℝ] F} {S : F →L[ℝ] F₂} (hT : IsFiniteIndex T) (hS : IsFiniteIndex S) :
    IsFiniteIndex (S ∘L T) ∧ index (S ∘L T) = index S + index T :=
  ((Fact.out : IndexCalculus) E F T).2.2.2.2.1 F₂ S hT hS

theorem isFiniteIndex_and_index_comp_isInvertible_eq [Fact IndexCalculus] {T : E →L[ℝ] F} (P : F →L[ℝ] F₂) (Q : E₂ →L[ℝ] E) (hT : IsFiniteIndex T)
    (hP : P.IsInvertible) (hQ : Q.IsInvertible) : IsFiniteIndex (P ∘L T ∘L Q) ∧ index (P ∘L T ∘L Q) = index T := by
  have hQ' := isFiniteIndex_and_index_eq_zero_of_isInvertible hQ
  have hP' := isFiniteIndex_and_index_eq_zero_of_isInvertible hP
  have h1 := isFiniteIndex_comp_and_index_comp_eq_add hQ'.1 hT
  have h2 := isFiniteIndex_comp_and_index_comp_eq_add h1.1 hP'.1
  refine ⟨h2.1, ?_⟩
  rw [h2.2, h1.2, hQ'.2, hP'.2]
  ring

theorem isFiniteIndex_prodMap_and_index_prodMap_eq_add [Fact IndexCalculus] {T : E →L[ℝ] F} {S : E₂ →L[ℝ] F₂} (hT : IsFiniteIndex T) (hS : IsFiniteIndex S) :
    IsFiniteIndex (T.prodMap S) ∧ index (T.prodMap S) = index T + index S :=
  ((Fact.out : IndexCalculus) E F T).2.2.2.2.2 E₂ F₂ S hT hS

theorem isFiniteIndex_stabilization_and_index_eq [Fact IndexCalculus] {T : E →L[ℝ] F} (hT : IsFiniteIndex T) (m n : ℕ) :
    IsFiniteIndex (stabilization T m n) ∧ index (stabilization T m n) = index T + m - n :=
  ((Fact.out : IndexCalculus) E F T).2.2.2.1 hT m n

theorem isInvertible_of_index_eq_zero_of_injective [Fact IndexCalculus] {T : E →L[ℝ] F} (hT : IsFiniteIndex T) (h0 : index T = 0)
    (hi : Function.Injective T) : T.IsInvertible :=
  ((Fact.out : IndexCalculus) E F T).2.1 hT h0 (Or.inl (LinearMap.ker_eq_bot.mpr hi))

theorem isFiniteIndex_of_retract [Fact ApproximableIsClosedIdeal] [Fact FiniteIndexParametrixCriterion] {M : E →L[ℝ] F} {B : E₂ →L[ℝ] F₂}
    (i : E₂ →L[ℝ] E) (q : E →L[ℝ] E₂) (j : F₂ →L[ℝ] F) (p : F →L[ℝ] F₂)
    (hqi : ∀ x, q (i x) = x) (hpj : ∀ y, p (j y) = y) (hMi : ∀ x, M (i x) = j (B x))
    (hpM : ∀ w, p (M w) = B (q w)) (hM : IsFiniteIndex M) : IsFiniteIndex B := by
  obtain ⟨S, h1, h2, -⟩ := ((Fact.out : FiniteIndexParametrixCriterion) E F M).1 hM
  refine ((Fact.out : FiniteIndexParametrixCriterion) E₂ F₂ B).2 (q ∘L S ∘L j) (q ∘L S ∘L j) ?_ ?_
  · have e : (q ∘L S ∘L j) ∘L B - 1 = q ∘L (S ∘L M - 1) ∘L i := by
      ext x; simp [hMi, hqi]
    rw [e]
    exact isCompactOperator_of_isFiniteRankLimit (isFiniteRankLimit_clm_comp _ (isFiniteRankLimit_comp_clm _ (((Fact.out : ApproximableIsClosedIdeal) E E E).1 _ h1)))
  · have e : B ∘L (q ∘L S ∘L j) - 1 = p ∘L (M ∘L S - 1) ∘L j := by
      ext y; simp [hpM, hpj]
    rw [e]
    exact isCompactOperator_of_isFiniteRankLimit (isFiniteRankLimit_clm_comp _ (isFiniteRankLimit_comp_clm _ (((Fact.out : ApproximableIsClosedIdeal) F F F).1 _ h2)))

theorem isFiniteIndex_of_prodMap_left [Fact ApproximableIsClosedIdeal] [Fact FiniteIndexParametrixCriterion] {T : E →L[ℝ] F} {S : E₂ →L[ℝ] F₂}
    (h : IsFiniteIndex (T.prodMap S)) : IsFiniteIndex T :=
  isFiniteIndex_of_retract (inl ℝ E E₂) (fst ℝ E E₂) (inl ℝ F F₂) (fst ℝ F F₂) (fun _ => rfl) (fun _ => rfl)
    (fun x => by simp) (fun w => by simp) h

theorem isFiniteIndex_of_prodMap_right [Fact ApproximableIsClosedIdeal] [Fact FiniteIndexParametrixCriterion] {T : E →L[ℝ] F} {S : E₂ →L[ℝ] F₂}
    (h : IsFiniteIndex (T.prodMap S)) : IsFiniteIndex S :=
  isFiniteIndex_of_retract (inr ℝ E E₂) (snd ℝ E E₂) (inr ℝ F F₂) (snd ℝ F F₂) (fun _ => rfl) (fun _ => rfl)
    (fun x => by simp) (fun w => by simp) h

end
end ProductDecompositionIndex
end MonopoleEquations
