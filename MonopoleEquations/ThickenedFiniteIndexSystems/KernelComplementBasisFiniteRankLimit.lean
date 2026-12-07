import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace KernelComplementBasis
open ContinuousLinearMap

variable {X Y L L' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']

section
variable {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

lemma compactPerturbationSign_eq_one_or_neg_one (T : E →L[ℝ] E) : compactPerturbationSign T = 1 ∨ compactPerturbationSign T = -1 := by
  unfold compactPerturbationSign; split_ifs <;> simp

lemma relativeSign_eq_one_or_neg_one (S T : E →L[ℝ] F) : relativeSign S T = 1 ∨ relativeSign S T = -1 := compactPerturbationSign_eq_one_or_neg_one _

variable [Fact ApproximableIsClosedIdeal]

lemma isFiniteRankLimit_of_finiteDimensional_codomain [FiniteDimensional ℝ F] (K : E →L[ℝ] F) : IsFiniteRankLimit K :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).1 K (((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.2.2.2.2.2.2 K (Or.inr ‹_›))

lemma isFiniteRankLimit_of_finiteDimensional_domain [FiniteDimensional ℝ E] (K : E →L[ℝ] F) : IsFiniteRankLimit K :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).1 K (((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.2.2.2.2.2.2 K (Or.inl ‹_›))

lemma isFiniteRankLimit_comp_left {K : E →L[ℝ] F} (S : F →L[ℝ] G) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (S ∘L K) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.1 K S h

lemma isFiniteRankLimit_comp_right {K : F →L[ℝ] G} (S : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (K ∘L S) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.2.1 K S h

lemma isFiniteRankLimit_add {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.1 K K' h h'

lemma isFiniteRankLimit_neg {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (-K) := by
  have := ((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.1 (-1) K h
  simpa using this

lemma isFiniteRankLimit_sub {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K - K') := by
  rw [sub_eq_add_neg]; exact isFiniteRankLimit_add h (isFiniteRankLimit_neg h')

lemma isFiniteRankLimit_zero : IsFiniteRankLimit (0 : E →L[ℝ] F) := by
  simpa using isFiniteRankLimit_comp_right (0 : E →L[ℝ] RealCoordinateSpace 0) (isFiniteRankLimit_of_finiteDimensional_domain (0 : RealCoordinateSpace 0 →L[ℝ] F))

lemma isFiniteRankLimit_conjugate (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (conjugate a b K) := by
  unfold conjugate
  exact isFiniteRankLimit_comp_left _ (isFiniteRankLimit_comp_right _ h)

lemma isCompactOperator_of_isFiniteRankLimit {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsCompactOperator K :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.2.2.2.2.2.1 K h

end

lemma conjugate_sub {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H) (X Y : E →L[ℝ] F) :
    conjugate a b (X - Y) = conjugate a b X - conjugate a b Y := by
  ext x; simp [conjugate]

lemma isInvertible_conjugate {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (a : E ≃L[ℝ] G) (b : F ≃L[ℝ] H) {T : E →L[ℝ] F}
    (h : T.IsInvertible) : (conjugate a b T).IsInvertible := by
  obtain ⟨A, rfl⟩ := h
  exact ⟨a.symm.trans (A.trans b), by ext x; simp [conjugate]⟩

lemma inverse_one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (1 : E →L[ℝ] E).inverse = 1 := by
  rw [← ringInverse_eq_inverse]; exact Ring.inverse_one _

variable {r : ℕ}

lemma det_mul_det_eq_one_of_apply_apply (A B : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r) (h : ∀ a, A (B a) = a) : A.det * B.det = 1 := by
  have e : (A : RealCoordinateSpace r →ₗ[ℝ] RealCoordinateSpace r) ∘ₗ (B : RealCoordinateSpace r →ₗ[ℝ] RealCoordinateSpace r) = LinearMap.id := by
    ext1 a; exact h a
  have := congrArg LinearMap.det e
  rw [LinearMap.det_comp, LinearMap.det_id] at this
  exact this

lemma det_pos_iff_det_pos_of_apply_apply (A B : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r) (h : ∀ a, A (B a) = a) : 0 < A.det ↔ 0 < B.det := by
  have := det_mul_det_eq_one_of_apply_apply A B h
  constructor
  · intro hA; by_contra hB; push Not at hB; nlinarith
  · intro hB; by_contra hA; push Not at hA; nlinarith

lemma exists_inverse_of_det_ne_zero (A : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r) (h : A.det ≠ 0) :
    ∃ B : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r, (∀ a, A (B a) = a) ∧ (∀ a, B (A a) = a) := by
  obtain ⟨u, hu⟩ := (LinearMap.isUnit_iff_isUnit_det (A : RealCoordinateSpace r →ₗ[ℝ] RealCoordinateSpace r)).2 (isUnit_iff_ne_zero.2 h)
  refine ⟨LinearMap.toContinuousLinearMap (↑u⁻¹ : RealCoordinateSpace r →ₗ[ℝ] RealCoordinateSpace r), fun a => ?_, fun a => ?_⟩
  · have := congrArg (fun f : Module.End ℝ (RealCoordinateSpace r) => f a) u.mul_inv
    simp only [Module.End.mul_apply, hu, Module.End.one_apply] at this
    exact this
  · have := congrArg (fun f : Module.End ℝ (RealCoordinateSpace r) => f a) u.inv_mul
    simp only [Module.End.mul_apply, hu, Module.End.one_apply] at this
    exact this

lemma isInvertible_of_two_sided_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A B : E →L[ℝ] E)
    (h1 : ∀ a, A (B a) = a) (h2 : ∀ a, B (A a) = a) : A.IsInvertible :=
  IsInvertible.of_inverse (g := B) (by ext1 a; exact h1 a) (by ext1 a; exact h2 a)

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {T : X →L[ℝ] F} {M : X →L[ℝ] F × RealCoordinateSpace r}

lemma isFiniteRankLimit_prod_sub_of_prod_zero_sub [Fact ApproximableIsClosedIdeal] (h : IsFiniteRankLimit (T.prod 0 - M)) (P : X →L[ℝ] RealCoordinateSpace r) : IsFiniteRankLimit (T.prod P - M) := by
  have e : T.prod P - M = (T.prod 0 - M) + (ContinuousLinearMap.inr ℝ F (RealCoordinateSpace r)) ∘L P := by
    ext x <;> simp <;> abel
  rw [e]
  exact isFiniteRankLimit_add h (isFiniteRankLimit_comp_left _ (isFiniteRankLimit_of_finiteDimensional_codomain P))

lemma isFiniteIndex_prod_and_index_eq_zero [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] (hM : M.IsInvertible)
    (h : IsFiniteRankLimit (T.prod 0 - M)) (P : X →L[ℝ] RealCoordinateSpace r) : IsFiniteIndex (T.prod P) ∧ index (T.prod P) = 0 := by
  obtain ⟨hF, hi⟩ := ((Fact.out : IndexCalculus) X (F × RealCoordinateSpace r) M).1 hM
  have hK : IsCompactOperator (T.prod P - M) := isCompactOperator_of_isFiniteRankLimit (isFiniteRankLimit_prod_sub_of_prod_zero_sub h P)
  have := ((Fact.out : IndexStability) X (F × RealCoordinateSpace r) M hF).2.1 _ hK
  have e : M + (T.prod P - M) = T.prod P := by abel
  rw [e] at this
  exact ⟨this.1, this.2.trans hi⟩

lemma isInvertible_prod_of_injective [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] (hM : M.IsInvertible)
    (h : IsFiniteRankLimit (T.prod 0 - M)) (P : X →L[ℝ] RealCoordinateSpace r) (hinj : Function.Injective (T.prod P)) :
    (T.prod P).IsInvertible := by
  obtain ⟨hF, hi⟩ := isFiniteIndex_prod_and_index_eq_zero hM h P
  exact ((Fact.out : IndexCalculus) X (F × RealCoordinateSpace r) (T.prod P)).2.1 hF hi
    (Or.inl (LinearMap.ker_eq_bot.2 hinj))

lemma index_eq_rank_of_prod_zero_sub [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] (hM : M.IsInvertible)
    (h : IsFiniteRankLimit (T.prod 0 - M)) (hT : IsFiniteIndex T) : index T = r := by
  have h0 := isFiniteIndex_prod_and_index_eq_zero hM h 0
  have hj : (ContinuousLinearMap.inl ℝ X (RealCoordinateSpace 0)).IsInvertible :=
    IsInvertible.of_inverse (g := ContinuousLinearMap.fst ℝ X (RealCoordinateSpace 0))
      (ContinuousLinearMap.ext fun ⟨u, z⟩ => by simp [Subsingleton.elim z 0]) (by ext1 u; simp)
  have e : T.prod (0 : X →L[ℝ] RealCoordinateSpace r) = stabilization T 0 r ∘L ContinuousLinearMap.inl ℝ X (RealCoordinateSpace 0) := by
    ext x <;> simp [stabilization]
  obtain ⟨hjF, hji⟩ := ((Fact.out : IndexCalculus) X (X × RealCoordinateSpace 0) (ContinuousLinearMap.inl ℝ X (RealCoordinateSpace 0))).1 hj
  obtain ⟨hsF, hsi⟩ := ((Fact.out : IndexCalculus) X F T).2.2.2.1 hT 0 r
  have := (((Fact.out : IndexCalculus) X (X × RealCoordinateSpace 0) (ContinuousLinearMap.inl ℝ X (RealCoordinateSpace 0))).2.2.2.2.1
    (F × RealCoordinateSpace r) (stabilization T 0 r) hjF hsF).2
  rw [← e, h0.2, hsi, hji] at this
  push_cast at this
  omega

lemma finrank_ker_eq_rank_of_surjective [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] (hM : M.IsInvertible)
    (h : IsFiniteRankLimit (T.prod 0 - M)) (hT : IsFiniteIndex T) (hs : Function.Surjective T) :
    FiniteDimensional ℝ T.ker ∧ Module.finrank ℝ T.ker = r := by
  have hi := index_eq_rank_of_prod_zero_sub hM h hT
  have hr : T.range = ⊤ := LinearMap.range_eq_top.2 hs
  unfold index at hi
  have : Module.finrank ℝ (F ⧸ T.range) = 0 := by
    rw [hr]
    exact Module.finrank_zero_of_subsingleton
  rw [this] at hi
  exact ⟨hT.finiteDimensional_ker, by omega⟩

lemma compactPerturbationSign_one_prodMap [Fact ApproximableIsClosedIdeal] [Fact RelativeSignCalculus] (A : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r) (hA : A.IsInvertible) :
    compactPerturbationSign ((1 : F →L[ℝ] F).prodMap A) = if 0 < A.det then 1 else -1 := by
  have RA := (Fact.out : RelativeSignCalculus) F F
  have h1 : (1 : F →L[ℝ] F).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ F, rfl⟩
  have hU : (1 : F × RealCoordinateSpace r →L[ℝ] F × RealCoordinateSpace r).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hc : IsFiniteRankLimit ((1 : F × RealCoordinateSpace r →L[ℝ] F × RealCoordinateSpace r) - stabilization (1 : F →L[ℝ] F) r r) := by
    have e : (1 : F × RealCoordinateSpace r →L[ℝ] F × RealCoordinateSpace r) - stabilization (1 : F →L[ℝ] F) r r =
        (ContinuousLinearMap.inr ℝ F (RealCoordinateSpace r)) ∘L ContinuousLinearMap.snd ℝ F (RealCoordinateSpace r) := by
      ext x <;> simp [stabilization]
    rw [e]
    exact isFiniteRankLimit_comp_left _ (isFiniteRankLimit_of_finiteDimensional_codomain _)
  have := (RA.2.2 1 1 h1 h1 (by simpa using (isFiniteRankLimit_zero : IsFiniteRankLimit (0 : F →L[ℝ] F)))).2.2.2 r A 1 hA hU hc
  have e1 : (1 : F →L[ℝ] F).prodMap (1 : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r) = 1 := by ext x <;> simp
  have e2 : ((1 : F →L[ℝ] F).prodMap A) ∘L (1 : F × RealCoordinateSpace r →L[ℝ] F × RealCoordinateSpace r) =
      (1 : F →L[ℝ] F).prodMap A := by ext x <;> simp
  rw [e1, e2, ((Fact.out : RelativeSignCalculus) (F × RealCoordinateSpace r) (F × RealCoordinateSpace r)).1 _ hU, one_mul] at this
  unfold relativeSign at this
  rw [inverse_one] at this
  have e3 : (1 : F × RealCoordinateSpace r →L[ℝ] F × RealCoordinateSpace r) ∘L ((1 : F →L[ℝ] F).prodMap A) =
      (1 : F →L[ℝ] F).prodMap A := by ext x <;> simp
  rw [e3] at this
  exact this

end

end KernelComplementBasis
end MonopoleEquations
