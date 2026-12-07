import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace InvariantOrientationSymmetryValuedGauge

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem isFiniteRankLimit_zero_coordinateSpace [Fact ApproximableIsClosedIdeal] (n : ℕ) : IsFiniteRankLimit (0 : E →L[ℝ] RealCoordinateSpace n) :=
  ((Fact.out : ApproximableIsClosedIdeal) E (RealCoordinateSpace n) (RealCoordinateSpace n)).1 _
    (((Fact.out : ApproximableIsClosedIdeal) E (RealCoordinateSpace n) (RealCoordinateSpace n)).2.2.2.2.2.2.2.2 _ (Or.inr inferInstance))

theorem isFiniteRankLimit_add_of_isFiniteRankLimit [Fact ApproximableIsClosedIdeal] {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.1 _ _ h h'

theorem isFiniteRankLimit_neg_of_isFiniteRankLimit [Fact ApproximableIsClosedIdeal] {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (-K) := by
  have := ((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.1 (-1) K h
  simpa using this

theorem isFiniteRankLimit_sub_of_isFiniteRankLimit [Fact ApproximableIsClosedIdeal] {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K - K') := by
  rw [sub_eq_add_neg]; exact isFiniteRankLimit_add_of_isFiniteRankLimit h (isFiniteRankLimit_neg_of_isFiniteRankLimit h')

theorem isFiniteRankLimit_postcomp {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [Fact ApproximableIsClosedIdeal] {K : E →L[ℝ] F} (S : F →L[ℝ] G) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (S ∘L K) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.1 K S h

theorem isFiniteRankLimit_precomp {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [Fact ApproximableIsClosedIdeal] {K : F →L[ℝ] G} (S : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (K ∘L S) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.2.1 K S h

theorem isFiniteRankLimit_prod_zero_of_isFiniteRankLimit [Fact ApproximableIsClosedIdeal] (n : ℕ) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) :
    IsFiniteRankLimit (K.prod (0 : E →L[ℝ] RealCoordinateSpace n)) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F (RealCoordinateSpace n)).2.2.2.2.2.2.1 K 0 h (isFiniteRankLimit_zero_coordinateSpace n)

theorem sub_prod_zero (n : ℕ) (A B : E →L[ℝ] F) :
    A.prod (0 : E →L[ℝ] RealCoordinateSpace n) - B.prod 0 = (A - B).prod 0 := by
  ext x <;> simp

theorem conjugate_sub {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') (A B : E →L[ℝ] F) :
    conjugate a b A - conjugate a b B = conjugate a b (A - B) := by
  ext x; simp [conjugate]

theorem isFiniteRankLimit_conjugate_of_isFiniteRankLimit {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F'] [Fact ApproximableIsClosedIdeal]
    (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (conjugate a b K) := by
  unfold conjugate
  exact isFiniteRankLimit_postcomp _ (isFiniteRankLimit_precomp _ h)

theorem isFiniteRankLimit_conjugate_sub_self_of_sub [Fact ApproximableIsClosedIdeal] (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) {S S0 : E →L[ℝ] F}
    (h : IsFiniteRankLimit (S - S0)) (h0 : IsFiniteRankLimit (conjugate a b S0 - S0)) : IsFiniteRankLimit (conjugate a b S - S) := by
  have e : conjugate a b S - S = conjugate a b (S - S0) + (conjugate a b S0 - S0) - (S - S0) := by
    rw [← conjugate_sub]; abel
  rw [e]; exact isFiniteRankLimit_sub_of_isFiniteRankLimit (isFiniteRankLimit_add_of_isFiniteRankLimit (isFiniteRankLimit_conjugate_of_isFiniteRankLimit a b h) h0) h

theorem conjugate_prodCongr_refl_prod_zero (n : ℕ) (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) (T : E →L[ℝ] F) :
    conjugate a (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) (T.prod (0 : E →L[ℝ] RealCoordinateSpace n)) = (conjugate a b T).prod 0 := by
  ext x <;> simp [conjugate]

theorem isInvertible_conjugate_of_isInvertible {E' F' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') {S : E →L[ℝ] F} (h : S.IsInvertible) :
    (conjugate a b S).IsInvertible := by
  unfold conjugate
  exact (ContinuousLinearMap.isInvertible_equiv (f := b)).comp
    (h.comp (ContinuousLinearMap.isInvertible_equiv (f := a.symm)))

end InvariantOrientationSymmetryValuedGauge
end MonopoleEquations
