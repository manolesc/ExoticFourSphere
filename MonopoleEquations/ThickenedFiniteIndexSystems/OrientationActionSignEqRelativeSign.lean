import MonopoleEquations.ThickenedFiniteIndexSystems.InvertibleStabilization
noncomputable section
namespace MonopoleEquations
namespace OrientationActionSign

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def equivProdRealCoordinateSpaceZero (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : E ≃L[ℝ] (E × RealCoordinateSpace 0) :=
  (ContinuousLinearEquiv.prodUnique ℝ E (RealCoordinateSpace 0)).symm

lemma conjugate_equivProdRealCoordinateSpaceZero (B : E →L[ℝ] F) : conjugate (equivProdRealCoordinateSpaceZero E) (equivProdRealCoordinateSpaceZero F) B = stabilization B 0 0 :=
  ContinuousLinearMap.ext fun _ => Prod.ext rfl (Subsingleton.elim _ _)

lemma conjugate_conjugate_equivProdRealCoordinateSpaceZero (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) (T : E →L[ℝ] F) :
    conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace 0))) (b.prodCongr (.refl ℝ (RealCoordinateSpace 0))) (conjugate (equivProdRealCoordinateSpaceZero E) (equivProdRealCoordinateSpaceZero F) T) =
      conjugate (equivProdRealCoordinateSpaceZero E) (equivProdRealCoordinateSpaceZero F) (conjugate a b T) :=
  ContinuousLinearMap.ext fun _ => Prod.ext rfl (Subsingleton.elim _ _)

lemma relativeSignConjugateProdRefl_eq_of_stabilizations (hC : ApproximableIsClosedIdeal) (hI : IndexCalculus) (hS : IndexStability) (hR : RelativeSignCalculus) {B : E →L[ℝ] F}
    (hB : IsFiniteIndex B) {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F} (hab : IsFiniteRankLimit (conjugate a b B - B))
    {m n : ℕ} {T : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)} (h1 : T.IsInvertible) (h2 : IsFiniteRankLimit (T - stabilization B m n))
    {m' n' : ℕ} {T' : (E × RealCoordinateSpace m') →L[ℝ] (F × RealCoordinateSpace n')} (h3 : T'.IsInvertible)
    (h4 : IsFiniteRankLimit (T' - stabilization B m' n')) : relativeSignConjugateProdRefl a b T = relativeSignConjugateProdRefl a b T' := by
  have i1 := index_add_sub_eq_zero_of_isInvertible hC hI hS hB h1 h2
  have i2 := index_add_sub_eq_zero_of_isInvertible hC hI hS hB h3 h4
  obtain ⟨T1, j1, j2, j3⟩ := exists_isInvertible_stabilization_of_eq_add hC hR hab h1 h2 m' (m + m') (n + m') rfl rfl
  obtain ⟨T2, k1, k2, k3⟩ := exists_isInvertible_stabilization_of_eq_add hC hR hab h3 h4 m (m + m') (n + m') (by omega) (by omega)
  rw [← j3, ← k3]
  exact relativeSignConjugateProdRefl_eq_of_isInvertible hC hR hab j1 j2 k1 k2

lemma orientationActionSign_eq_relativeSignConjugateProdRefl (hC : ApproximableIsClosedIdeal) (hI : IndexCalculus) (hS : IndexStability) (hR : RelativeSignCalculus) {B : E →L[ℝ] F}
    (hB : IsFiniteIndex B) {a : E ≃L[ℝ] E} {b : F ≃L[ℝ] F} (hab : IsFiniteRankLimit (conjugate a b B - B))
    {m n : ℕ} {T : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)} (h1 : T.IsInvertible) (h2 : IsFiniteRankLimit (T - stabilization B m n)) :
    orientationActionSign B a b = relativeSignConjugateProdRefl a b T := by
  unfold orientationActionSign
  split_ifs with h
  · exact (h m n T h1 h2).symm
  · push Not at h
    obtain ⟨m', n', T', h3, h4, h5⟩ := h
    have e := relativeSignConjugateProdRefl_eq_of_stabilizations hC hI hS hR hB hab h1 h2 h3 h4
    have e' : relativeSignConjugateProdRefl a b T' ≠ 1 := h5
    rcases relativeSign_eq_one_or_neg_one T' (conjugate (a.prodCongr (.refl ℝ (RealCoordinateSpace m'))) (b.prodCongr (.refl ℝ (RealCoordinateSpace n'))) T')
      with h | h
    · exact absurd h e'
    · rw [e]; exact h.symm

end OrientationActionSign

open OrientationActionSign in
theorem orientationActionSignEqRelativeSign_of_indexCalculus [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact RelativeSignCalculus] : OrientationActionSignEqRelativeSign := by
  intro E _ _ _ F _ _ _ B hB
  have hC : ApproximableIsClosedIdeal := Fact.out
  have hI : IndexCalculus := Fact.out
  have hS : IndexStability := Fact.out
  have hR : RelativeSignCalculus := Fact.out
  refine ⟨exists_isInvertible_sub_stabilization hC hI hB, fun a b hab => ⟨fun m n T h1 h2 => orientationActionSign_eq_relativeSignConjugateProdRefl hC hI hS hR hB hab h1 h2,
    fun T h1 h2 => ?_⟩⟩
  have k1 : (conjugate (equivProdRealCoordinateSpaceZero E) (equivProdRealCoordinateSpaceZero F) T).IsInvertible := isInvertible_conjugate _ _ h1
  have k2 : IsFiniteRankLimit (conjugate (equivProdRealCoordinateSpaceZero E) (equivProdRealCoordinateSpaceZero F) T - stabilization B 0 0) := by
    rw [← conjugate_equivProdRealCoordinateSpaceZero B, ← conjugate_sub]; exact isFiniteRankLimit_conjugate hC _ _ h2
  rw [orientationActionSign_eq_relativeSignConjugateProdRefl hC hI hS hR hB hab k1 k2]
  unfold relativeSignConjugateProdRefl
  rw [conjugate_conjugate_equivProdRealCoordinateSpaceZero]
  have hd : IsFiniteRankLimit (conjugate a b T - T) := by
    have e : conjugate a b T - T = conjugate a b (T - B) + (conjugate a b B - B) - (T - B) := by
      rw [conjugate_sub]; abel
    rw [e]; exact isFiniteRankLimit_sub hC (isFiniteRankLimit_add hC (isFiniteRankLimit_conjugate hC _ _ h2) hab) h2
  exact (((hR E F).2.2 T (conjugate a b T) h1 (isInvertible_conjugate a b h1) hd).2.1 _ _ (equivProdRealCoordinateSpaceZero E) (equivProdRealCoordinateSpaceZero F))

instance instFactOrientationActionSignEqRelativeSign
    [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] [Fact RelativeSignCalculus] : Fact OrientationActionSignEqRelativeSign :=
  ⟨orientationActionSignEqRelativeSign_of_indexCalculus⟩

end MonopoleEquations
