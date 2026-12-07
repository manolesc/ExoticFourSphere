import MonopoleEquations.ThickenedFiniteIndexSystems.RelativeSignConjugateProdRefl
noncomputable section
namespace MonopoleEquations
namespace OrientationActionSign

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

lemma isFiniteRankLimit_conjugate_prodCongr_sub_self (hC : ApproximableIsClosedIdeal) {B : E →L[ℝ] F} {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F}
    (hab : IsFiniteRankLimit (conjugate a b B - B)) {m n : ℕ} {T : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)}
    (hT : IsFiniteRankLimit (T - stabilization B m n)) :
    IsFiniteRankLimit (conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) T - T) := by
  have e : conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) T - T =
      conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) (T - stabilization B m n) +
        stabilization (conjugate a b B - B) m n - (T - stabilization B m n) := by
    rw [conjugate_sub, conjugate_prodCongr_stabilization, stabilization_sub]; abel
  rw [e]
  exact isFiniteRankLimit_sub hC (isFiniteRankLimit_add hC (isFiniteRankLimit_conjugate hC _ _ hT) (isFiniteRankLimit_prodMap_zero hC hab)) hT

lemma relativeSignConjugateProdRefl_eq_of_isInvertible (hC : ApproximableIsClosedIdeal) (hR : RelativeSignCalculus) {B : E →L[ℝ] F} {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F}
    (hab : IsFiniteRankLimit (conjugate a b B - B)) {m n : ℕ} {T T' : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)}
    (hT : T.IsInvertible) (hTc : IsFiniteRankLimit (T - stabilization B m n))
    (hT' : T'.IsInvertible) (hTc' : IsFiniteRankLimit (T' - stabilization B m n)) : relativeSignConjugateProdRefl a b T = relativeSignConjugateProdRefl a b T' := by
  unfold relativeSignConjugateProdRefl
  have h1 : IsFiniteRankLimit (T' - T) := by
    have := isFiniteRankLimit_sub hC hTc' hTc; rwa [sub_sub_sub_cancel_right] at this
  have h1' : IsFiniteRankLimit (T - T') := by
    have := isFiniteRankLimit_sub hC hTc hTc'; rwa [sub_sub_sub_cancel_right] at this
  have hc := isFiniteRankLimit_conjugate_prodCongr_sub_self hC hab hTc
  have hc' := isFiniteRankLimit_conjugate_prodCongr_sub_self hC hab hTc'
  have hc2 : IsFiniteRankLimit (conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) T - T') := by
    have := isFiniteRankLimit_sub hC hc h1; rwa [sub_sub_sub_cancel_right] at this
  have iC := isInvertible_conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) hT
  have iC' := isInvertible_conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) hT'
  obtain ⟨_, r2, r3⟩ := hR (E × RealCoordinateSpace m) (F × RealCoordinateSpace n)
  have s1 := (r2 _ _ _ hT hT' iC h1 hc).1
  have s2 := (r2 _ _ _ hT' iC' iC hc' hc2).1
  have s3 := (r3 _ _ hT' hT h1').2.1 (E × RealCoordinateSpace m) (F × RealCoordinateSpace n)
    (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n)))
  have s4 := (r2 _ _ _ hT hT' hT h1 (by rw [sub_self]; exact isFiniteRankLimit_zero hC)).2
  rw [s1, s2, s3, s4]
  rcases relativeSign_eq_one_or_neg_one T T' with h | h <;> rw [h] <;> ring

lemma exists_isInvertible_stabilization_add (hC : ApproximableIsClosedIdeal) (hR : RelativeSignCalculus) {B : E →L[ℝ] F} {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F}
    (hab : IsFiniteRankLimit (conjugate a b B - B)) {m n : ℕ} {T : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)}
    (hT : T.IsInvertible) (hTc : IsFiniteRankLimit (T - stabilization B m n)) (k : ℕ) :
    ∃ T'' : (E × RealCoordinateSpace (m + k)) →L[ℝ] (F × RealCoordinateSpace (n + k)), T''.IsInvertible ∧
      IsFiniteRankLimit (T'' - stabilization B (m + k) (n + k)) ∧ relativeSignConjugateProdRefl a b T'' = relativeSignConjugateProdRefl a b T := by
  have hP : (T.prodMap (1 : RealCoordinateSpace k →L[ℝ] RealCoordinateSpace k)).IsInvertible :=
    isInvertible_prodMap hT (ContinuousLinearEquiv.refl ℝ (RealCoordinateSpace k))
  have iC := isInvertible_conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) hT
  have hP' : ((conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) T).prodMap
      (1 : RealCoordinateSpace k →L[ℝ] RealCoordinateSpace k)).IsInvertible := isInvertible_prodMap iC (ContinuousLinearEquiv.refl ℝ (RealCoordinateSpace k))
  have hc := isFiniteRankLimit_conjugate_prodCongr_sub_self hC hab hTc
  refine ⟨conjugate (prodProdEquivProdAdd E m k) (prodProdEquivProdAdd F n k) (T.prodMap 1), isInvertible_conjugate _ _ hP, ?_, ?_⟩
  · rw [← conjugate_prodProdEquivProdAdd_stabilization B m n k, ← conjugate_sub, prodMap_one_sub_prodMap_zero]
    exact isFiniteRankLimit_conjugate hC _ _ (isFiniteRankLimit_add hC (isFiniteRankLimit_prodMap_zero hC hTc) (isFiniteRankLimit_zero_prodMap hC 1))
  · unfold relativeSignConjugateProdRefl
    rw [conjugate_prodCongr_conjugate_prodProdEquivProdAdd]
    have hd : IsFiniteRankLimit ((conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) T).prodMap
        (1 : RealCoordinateSpace k →L[ℝ] RealCoordinateSpace k) - T.prodMap 1) := by
      have : (conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) T).prodMap
          (1 : RealCoordinateSpace k →L[ℝ] RealCoordinateSpace k) - T.prodMap 1 =
          (conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n))) T - T).prodMap
            (0 : RealCoordinateSpace k →L[ℝ] RealCoordinateSpace k) := by
        ext x <;> simp
      rw [this]; exact isFiniteRankLimit_prodMap_zero hC hc
    obtain ⟨_, _, r3⟩ := hR (E × RealCoordinateSpace m) (F × RealCoordinateSpace n)
    have i1 : (1 : RealCoordinateSpace k →L[ℝ] RealCoordinateSpace k).IsInvertible := ⟨.refl ℝ _, rfl⟩
    obtain ⟨_, _, r3'⟩ := hR ((E × RealCoordinateSpace m) × RealCoordinateSpace k) ((F × RealCoordinateSpace n) × RealCoordinateSpace k)
    rw [(r3' _ _ hP hP' hd).2.1 _ _ (prodProdEquivProdAdd E m k) (prodProdEquivProdAdd F n k),
      (r3 _ _ hT iC hc).2.2.1 (RealCoordinateSpace k) (RealCoordinateSpace k) 1 1 i1 i1 (by rw [sub_self]; exact isFiniteRankLimit_zero hC),
      (hR (RealCoordinateSpace k) (RealCoordinateSpace k)).1 1 i1, mul_one]

lemma exists_isInvertible_stabilization_of_eq_add (hC : ApproximableIsClosedIdeal) (hR : RelativeSignCalculus) {B : E →L[ℝ] F} {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F}
    (hab : IsFiniteRankLimit (conjugate a b B - B)) {m n : ℕ} {T : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)}
    (hT : T.IsInvertible) (hTc : IsFiniteRankLimit (T - stabilization B m n)) (k p q : ℕ) (hp : p = m + k)
    (hq : q = n + k) :
    ∃ T'' : (E × RealCoordinateSpace p) →L[ℝ] (F × RealCoordinateSpace q), T''.IsInvertible ∧
      IsFiniteRankLimit (T'' - stabilization B p q) ∧ relativeSignConjugateProdRefl a b T'' = relativeSignConjugateProdRefl a b T := by
  subst hp hq; exact exists_isInvertible_stabilization_add hC hR hab hT hTc k

lemma index_add_sub_eq_zero_of_isInvertible (hC : ApproximableIsClosedIdeal) (hI : IndexCalculus) (hS : IndexStability) {B : E →L[ℝ] F} (hB : IsFiniteIndex B)
    {m n : ℕ} {T : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)}
    (hT : T.IsInvertible) (hTc : IsFiniteRankLimit (T - stabilization B m n)) : index B + (m : ℤ) - n = 0 := by
  obtain ⟨hFs, hind⟩ := (hI E F B).2.2.2.1 hB m n
  have h0 := ((hI _ _ T).1 hT).2
  have hK : IsCompactOperator (T - stabilization B m n) := (hC _ _ (F × RealCoordinateSpace n)).2.2.2.2.2.2.2.1 _ hTc
  have h := ((hS _ _ (stabilization B m n) hFs).2.1 _ hK).2
  rw [show stabilization B m n + (T - stabilization B m n) = T by abel] at h
  omega

lemma exists_isInvertible_sub_stabilization (hC : ApproximableIsClosedIdeal) (hI : IndexCalculus) {B : E →L[ℝ] F} (hB : IsFiniteIndex B) :
    ∃ (m n : ℕ) (T : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)), T.IsInvertible ∧ IsFiniteRankLimit (T - stabilization B m n) := by
  obtain ⟨hFs, hind⟩ := (hI E F B).2.2.2.1 hB (-(index B)).toNat (index B).toNat
  obtain ⟨K, hK, hinv⟩ := (hI _ _ _).2.2.1 hFs (by rw [hind]; omega)
  refine ⟨_, _, _, hinv, ?_⟩
  rw [add_sub_cancel_left]
  exact (hC _ _ F).1 K hK

end OrientationActionSign
end MonopoleEquations
