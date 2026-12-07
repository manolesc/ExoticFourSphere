import Mathlib
import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
import MonopoleEquations.ThickenedFiniteIndexSystems.BlockOperator
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace OrientationActionSignComplex

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem compactPerturbationSign_eq_one_or_neg_one (T : X →L[ℝ] X) : compactPerturbationSign T = 1 ∨ compactPerturbationSign T = -1 := by
  unfold compactPerturbationSign; split_ifs <;> simp

theorem one_mem_invertibleCompactPerturbations [Fact ApproximableIsClosedIdeal] : (1 : X →L[ℝ] X) ∈ invertibleCompactPerturbations X :=
  ⟨⟨ContinuousLinearEquiv.refl ℝ X, rfl⟩, by simpa using (isFiniteRankLimit_zero : IsFiniteRankLimit (0 : X →L[ℝ] X))⟩

theorem compactPerturbationSign_one [Fact ApproximableIsClosedIdeal] : compactPerturbationSign (1 : X →L[ℝ] X) = 1 := by
  unfold compactPerturbationSign; rw [if_pos (JoinedIn.refl one_mem_invertibleCompactPerturbations)]

theorem neg_one_mem_invertibleCompactPerturbations [Fact ApproximableIsClosedIdeal] (k : ℕ) : (-1 : RealCoordinateSpace k →L[ℝ] RealCoordinateSpace k) ∈ invertibleCompactPerturbations (RealCoordinateSpace k) :=
  ⟨⟨ContinuousLinearEquiv.neg ℝ, by ext; simp⟩, isFiniteRankLimit_of_finiteDimensional_domain _⟩

theorem compactPerturbationSign_neg_one [Fact ApproximableIsClosedIdeal] [Fact SignFiniteRankEqDetSign] (k : ℕ) :
    compactPerturbationSign (-1 : RealCoordinateSpace k →L[ℝ] RealCoordinateSpace k) = if Even k then 1 else -1 := by
  have hV : ∀ x ∈ (⊤ : Submodule ℝ (RealCoordinateSpace k)), ((-1 : RealCoordinateSpace k →L[ℝ] RealCoordinateSpace k) : RealCoordinateSpace k →ₗ[ℝ] RealCoordinateSpace k) x ∈
      (⊤ : Submodule ℝ (RealCoordinateSpace k)) := fun _ _ => trivial
  have h := (Fact.out : SignFiniteRankEqDetSign) (RealCoordinateSpace k) (-1) ⊤ hV (neg_one_mem_invertibleCompactPerturbations k).1 (fun _ => trivial)
  have hdet : LinearMap.det (((-1 : RealCoordinateSpace k →L[ℝ] RealCoordinateSpace k) : RealCoordinateSpace k →ₗ[ℝ] RealCoordinateSpace k).restrict hV) =
      (-1) ^ k := by
    have e : ((-1 : RealCoordinateSpace k →L[ℝ] RealCoordinateSpace k) : RealCoordinateSpace k →ₗ[ℝ] RealCoordinateSpace k).restrict hV =
        (-1 : ℝ) • LinearMap.id := LinearMap.ext fun x => Subtype.ext (by simp)
    rw [e, LinearMap.det_smul, LinearMap.det_id, finrank_top, finrank_euclideanSpace_fin, mul_one]
  rw [hdet] at h
  split_ifs with hk
  · exact h.2 (by rw [hk.neg_one_pow]; norm_num)
  · have hodd : Odd k := Nat.not_even_iff_odd.1 hk
    rcases compactPerturbationSign_eq_one_or_neg_one (-1 : RealCoordinateSpace k →L[ℝ] RealCoordinateSpace k) with h1 | h1
    · have := h.1 h1; rw [hodd.neg_one_pow] at this; norm_num at this
    · exact h1

abbrev idProdNeg (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) :
    (X × RealCoordinateSpace k) →L[ℝ] (X × RealCoordinateSpace k) := (1 : X →L[ℝ] X).prodMap (-1 : RealCoordinateSpace k →L[ℝ] RealCoordinateSpace k)

theorem idProdNeg_mem_and_compactPerturbationSign_eq [Fact ApproximableIsClosedIdeal] [Fact SignIsLocallyConstantHom] [Fact SignFiniteRankEqDetSign] (k : ℕ) :
    idProdNeg X k ∈ invertibleCompactPerturbations (X × RealCoordinateSpace k) ∧ compactPerturbationSign (idProdNeg X k) = if Even k then 1 else -1 := by
  obtain ⟨h1, h2⟩ := ((Fact.out : SignIsLocallyConstantHom) X).2.2.2.2 (RealCoordinateSpace k) 1 one_mem_invertibleCompactPerturbations (-1) (neg_one_mem_invertibleCompactPerturbations k)
  exact ⟨h1, by rw [h2, compactPerturbationSign_one, compactPerturbationSign_neg_one, one_mul]⟩

theorem relativeSign_idProdNeg_comp [Fact ApproximableIsClosedIdeal] [Fact SignIsLocallyConstantHom] [Fact SignFiniteRankEqDetSign] {m n : ℕ}
    (T : (X × RealCoordinateSpace m) →L[ℝ] (Y × RealCoordinateSpace n)) (hT : T.IsInvertible) :
    relativeSign T (idProdNeg Y n ∘L T ∘L idProdNeg X m) =
      (if Even n then 1 else -1) * (if Even m then 1 else -1) := by
  obtain ⟨eT, rfl⟩ := hT
  unfold relativeSign
  rw [ContinuousLinearMap.inverse_equiv]
  have e : (eT.symm : (Y × RealCoordinateSpace n) →L[ℝ] (X × RealCoordinateSpace m)) ∘L (idProdNeg Y n ∘L (eT : _ →L[ℝ] _) ∘L idProdNeg X m) =
      conjugate eT.symm eT.symm (idProdNeg Y n) ∘L idProdNeg X m := by
    refine ContinuousLinearMap.ext fun z => ?_
    simp [conjugate]
  obtain ⟨hY1, hY2⟩ := idProdNeg_mem_and_compactPerturbationSign_eq (X := Y) n
  obtain ⟨hX1, hX2⟩ := idProdNeg_mem_and_compactPerturbationSign_eq (X := X) m
  obtain ⟨hc1, hc2⟩ := ((Fact.out : SignIsLocallyConstantHom) (Y × RealCoordinateSpace n)).2.2.2.1 (X × RealCoordinateSpace m) eT.symm _ hY1
  obtain ⟨-, hp2⟩ := ((Fact.out : SignIsLocallyConstantHom) (X × RealCoordinateSpace m)).1 _ hc1 _ hX1
  rw [e, hp2, hc2, hY2, hX2]

theorem conjugate_neg_blockOperator {m n : ℕ} (B : E →L[ℝ] F) (K : RealCoordinateSpace m →L[ℝ] F) (P : E →L[ℝ] RealCoordinateSpace n)
    (a : E ≃L[ℝ] E) (b : F ≃L[ℝ] F) (ha : ∀ x, a x = -x) (hb : ∀ y, b y = -y) :
    conjugate (a.prodCongr (.refl ℝ _)) (b.prodCongr (.refl ℝ _)) (blockOperator B K P) =
      idProdNeg F n ∘L blockOperator B K P ∘L idProdNeg E m := by
  have has : ∀ x, a.symm x = -x := fun x => by
    rw [ContinuousLinearEquiv.symm_apply_eq, ha, neg_neg]
  refine ContinuousLinearMap.ext fun ⟨x, v⟩ => ?_
  simp [conjugate, has, hb, add_comm]

theorem index_eq_of_stabilization [Fact ApproximableIsClosedIdeal] [Fact IndexCalculus] [Fact IndexStability] {m n : ℕ} (B : E →L[ℝ] F)
    (hB : IsFiniteIndex B) (T : (E × RealCoordinateSpace m) →L[ℝ] (F × RealCoordinateSpace n)) (hT : T.IsInvertible)
    (hc : IsFiniteRankLimit (T - stabilization B m n)) : index B = (n : ℤ) - m := by
  obtain ⟨hS1, hS2⟩ := ((Fact.out : IndexCalculus) E F B).2.2.2.1 hB m n
  have hK : IsCompactOperator (T - stabilization B m n) :=
    ((Fact.out : ApproximableIsClosedIdeal) (E × RealCoordinateSpace m) (F × RealCoordinateSpace n) (F × RealCoordinateSpace n)).2.2.2.2.2.2.2.1 _ hc
  obtain ⟨-, h2⟩ := ((Fact.out : IndexStability) (E × RealCoordinateSpace m) (F × RealCoordinateSpace n) (stabilization B m n) hS1).2.1 _ hK
  rw [add_sub_cancel] at h2
  have h0 := (((Fact.out : IndexCalculus) (E × RealCoordinateSpace m) (F × RealCoordinateSpace n) T).1 hT).2
  omega

end OrientationActionSignComplex
end MonopoleEquations
