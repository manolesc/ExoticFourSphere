import MonopoleEquations.ThickenedFiniteIndexSystems.CompactPerturbationInverses
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace RelativeSignAlgebra
open ContinuousLinearMap

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

lemma relativeSign_self [Fact ApproximableIsClosedIdeal] (S : E →L[ℝ] F) (hS : S.IsInvertible) : relativeSign S S = 1 := by
  unfold relativeSign compactPerturbationSign
  rw [inverse_comp_self hS, if_pos]
  refine JoinedIn.refl ⟨isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ E), ?_⟩
  rw [sub_self]
  refine isFiniteRankLimit_of_isFiniteRank (K := (0 : E →L[ℝ] E)) ?_
  unfold IsFiniteRank
  have h0 : LinearMap.range ((0 : E →L[ℝ] E) : E →ₗ[ℝ] E) = ⊥ := by
    rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
  rw [h0]; infer_instance

lemma relativeSign_trans_and_symm [Fact ApproximableIsClosedIdeal] [Fact SignIsLocallyConstantHom] (S T U : E →L[ℝ] F) (hS : S.IsInvertible)
    (hT : T.IsInvertible) (hU : U.IsInvertible) (hTS : IsFiniteRankLimit (T - S)) (hUS : IsFiniteRankLimit (U - S)) :
    relativeSign S U = relativeSign S T * relativeSign T U ∧ relativeSign T S = relativeSign S T := by
  have G := (Fact.out : SignIsLocallyConstantHom) E
  have h1 := inverse_comp_mem_invertibleCompactPerturbations hS hT hTS
  have hUT : IsFiniteRankLimit (U - T) := by
    have := isFiniteRankLimit_sub hUS hTS; rwa [sub_sub_sub_cancel_right] at this
  have h2 := inverse_comp_mem_invertibleCompactPerturbations hT hU hUT
  unfold relativeSign
  constructor
  · have e : S.inverse ∘L U = (S.inverse ∘L T) ∘L (T.inverse ∘L U) := by
      ext x; simp [hT.self_apply_inverse]
    rw [e, (G.1 _ h1 _ h2).2]
  · rw [← inverse_inverse_comp hS hT, (G.2.1 _ h1).2]

lemma eventually_relativeSign_eq [Fact ApproximableIsClosedIdeal] [Fact SignIsLocallyConstantHom] (S T : E →L[ℝ] F) (hS : S.IsInvertible)
    (hT : T.IsInvertible) (h : IsFiniteRankLimit (T - S)) :
    ∀ᶠ p : (E →L[ℝ] F) × (E →L[ℝ] F) in 𝓝 (S, T), IsFiniteRankLimit (p.2 - p.1) → relativeSign p.1 p.2 = relativeSign S T := by
  have G := (Fact.out : SignIsLocallyConstantHom) E
  have hX := inverse_comp_mem_invertibleCompactPerturbations hS hT h
  have h3 := G.2.2.1 _ hX
  rw [eventually_nhdsWithin_iff] at h3
  have hf : ContinuousAt (fun p : (E →L[ℝ] F) × (E →L[ℝ] F) => p.1.inverse ∘L p.2) (S, T) :=
    have hi : ContinuousAt (fun p : (E →L[ℝ] F) × (E →L[ℝ] F) => p.1.inverse) (S, T) :=
      ContinuousAt.comp (g := ContinuousLinearMap.inverse) (f := Prod.fst) (x := (S, T))
        (hS.contDiffAt_map_inverse (n := 0)).continuousAt continuousAt_fst
    hi.clm_comp continuousAt_snd
  have h4 := hf.eventually h3
  have o1 : ∀ᶠ p : (E →L[ℝ] F) × (E →L[ℝ] F) in 𝓝 (S, T), p.1.IsInvertible :=
    (ContinuousLinearEquiv.isOpen.preimage continuous_fst).mem_nhds hS
  have o2 : ∀ᶠ p : (E →L[ℝ] F) × (E →L[ℝ] F) in 𝓝 (S, T), p.2.IsInvertible :=
    (ContinuousLinearEquiv.isOpen.preimage continuous_snd).mem_nhds hT
  filter_upwards [h4, o1, o2] with p h4 h1 h2 hc
  exact h4 (inverse_comp_mem_invertibleCompactPerturbations h1 h2 hc)

lemma relativeSign_conjugate [Fact ApproximableIsClosedIdeal] [Fact SignIsLocallyConstantHom] (S T : E →L[ℝ] F) (hS : S.IsInvertible)
    (hT : T.IsInvertible) (h : IsFiniteRankLimit (T - S)) {E' F' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [CompleteSpace F'] (a : E ≃L[ℝ] E') (b : F ≃L[ℝ] F') :
    relativeSign (conjugate a b S) (conjugate a b T) = relativeSign S T := by
  have G := (Fact.out : SignIsLocallyConstantHom) E
  have hX := inverse_comp_mem_invertibleCompactPerturbations hS hT h
  unfold relativeSign
  have e : (conjugate a b S).inverse ∘L conjugate a b T = conjugate a a (S.inverse ∘L T) := by
    simp only [conjugate, inverse_equiv_comp, inverse_comp_equiv]
    ext x; simp
  rw [e, (G.2.2.2.1 E' a _ hX).2]

lemma relativeSign_prodMap [Fact ApproximableIsClosedIdeal] [Fact SignIsLocallyConstantHom] (S T : E →L[ℝ] F) (hS : S.IsInvertible)
    (hT : T.IsInvertible) (h : IsFiniteRankLimit (T - S)) {E' F' : Type} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [CompleteSpace F'] (S' T' : E' →L[ℝ] F') (hS' : S'.IsInvertible) (hT' : T'.IsInvertible)
    (h' : IsFiniteRankLimit (T' - S')) :
    relativeSign (S.prodMap S') (T.prodMap T') = relativeSign S T * relativeSign S' T' := by
  have h1 := inverse_comp_mem_invertibleCompactPerturbations hS hT h
  have h2 := inverse_comp_mem_invertibleCompactPerturbations hS' hT' h'
  unfold relativeSign
  have e : (S.prodMap S').inverse ∘L (T.prodMap T') =
      (S.inverse ∘L T).prodMap (S'.inverse ∘L T') := by
    rw [inverse_prodMap hS hS']; ext x <;> simp
  rw [e, (((Fact.out : SignIsLocallyConstantHom) E).2.2.2.2 E' _ h1 _ h2).2]

lemma compactPerturbationSign_one_prodMap [Fact ApproximableIsClosedIdeal] [Fact SignFiniteRankEqDetSign] (n : ℕ) (A : RealCoordinateSpace n →L[ℝ] RealCoordinateSpace n)
    (hA : A.IsInvertible) :
    compactPerturbationSign ((1 : E →L[ℝ] E).prodMap A) = if 0 < A.det then 1 else -1 := by
  set P := (1 : E →L[ℝ] E).prodMap A with hP
  let V := LinearMap.range (LinearMap.inr ℝ E (RealCoordinateSpace n))
  have hinv : ∀ x ∈ V, (P : E × RealCoordinateSpace n →ₗ[ℝ] E × RealCoordinateSpace n) x ∈ V := by
    rintro _ ⟨y, rfl⟩; exact ⟨A y, by simp [P]⟩
  have hPi : P.IsInvertible := isInvertible_prodMap ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩ hA
  have hV : ∀ x, P x - x ∈ V := fun x => ⟨A x.2 - x.2, by ext <;> simp [P]⟩
  have key := (Fact.out : SignFiniteRankEqDetSign) (E × RealCoordinateSpace n) P V hinv hPi hV
  have hdet : LinearMap.det ((P : E × RealCoordinateSpace n →ₗ[ℝ] E × RealCoordinateSpace n).restrict hinv) = A.det := by
    let φ := LinearEquiv.ofInjective (LinearMap.inr ℝ E (RealCoordinateSpace n)) LinearMap.inr_injective
    have : (P : E × RealCoordinateSpace n →ₗ[ℝ] E × RealCoordinateSpace n).restrict hinv =
        (φ : RealCoordinateSpace n →ₗ[ℝ] V) ∘ₗ (A : RealCoordinateSpace n →ₗ[ℝ] RealCoordinateSpace n) ∘ₗ (φ.symm : V →ₗ[ℝ] RealCoordinateSpace n) := by
      apply LinearMap.ext; intro v
      obtain ⟨y, rfl⟩ := φ.surjective v
      apply Subtype.ext
      simp [φ, P]
    rw [this, LinearMap.det_conj]
  rw [hdet] at key
  rcases compactPerturbationSign_eq_one_or_neg_one P with h | h
  · rw [h, if_pos (key.1 h)]
  · rw [h, if_neg]
    intro hd; have := key.2 hd; rw [h] at this; norm_num at this

lemma relativeSign_prodMap_comp [Fact ApproximableIsClosedIdeal] [Fact SignFiniteRankEqDetSign] [Fact SignIsLocallyConstantHom] (S : E →L[ℝ] F) (hS : S.IsInvertible)
    (n : ℕ) (A : RealCoordinateSpace n →L[ℝ] RealCoordinateSpace n) (U : (E × RealCoordinateSpace n) →L[ℝ] (F × RealCoordinateSpace n)) (hA : A.IsInvertible)
    (hU : U.IsInvertible) (hc : IsFiniteRankLimit (U - stabilization S n n)) :
    relativeSign (S.prodMap (1 : RealCoordinateSpace n →L[ℝ] RealCoordinateSpace n)) (((1 : F →L[ℝ] F).prodMap A) ∘L U) =
      relativeSign (S.prodMap (1 : RealCoordinateSpace n →L[ℝ] RealCoordinateSpace n)) U * (if 0 < A.det then 1 else -1) := by
  have G := (Fact.out : SignIsLocallyConstantHom) (E × RealCoordinateSpace n)
  set S1 := S.prodMap (1 : RealCoordinateSpace n →L[ℝ] RealCoordinateSpace n) with hS1d
  have h1i : (1 : RealCoordinateSpace n →L[ℝ] RealCoordinateSpace n).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  have hS1 : S1.IsInvertible := isInvertible_prodMap hS h1i
  have hd : S1 - stabilization S n n = (ContinuousLinearMap.inr ℝ F (RealCoordinateSpace n)) ∘L
      ((1 : RealCoordinateSpace n →L[ℝ] RealCoordinateSpace n) ∘L ContinuousLinearMap.snd ℝ E (RealCoordinateSpace n)) := by
    ext x <;> simp [S1, stabilization]
  have hc1 : IsFiniteRankLimit (U - S1) := by
    have h0 : IsFiniteRankLimit (S1 - stabilization S n n) := by
      rw [hd]; exact isFiniteRankLimit_clm_comp _ (isFiniteRankLimit_comp_clm _ (isFiniteRankLimit_of_finiteDimensional_domain _))
    have := isFiniteRankLimit_sub hc h0
    rwa [sub_sub_sub_cancel_right] at this
  have hX := inverse_comp_mem_invertibleCompactPerturbations hS1 hU hc1
  have hP : (1 : E →L[ℝ] E).prodMap A ∈ invertibleCompactPerturbations (E × RealCoordinateSpace n) := by
    refine ⟨isInvertible_prodMap ⟨ContinuousLinearEquiv.refl ℝ E, rfl⟩ hA, ?_⟩
    have : (1 : E →L[ℝ] E).prodMap A - 1 = (ContinuousLinearMap.inr ℝ E (RealCoordinateSpace n)) ∘L
        ((A - 1) ∘L ContinuousLinearMap.snd ℝ E (RealCoordinateSpace n)) := by
      ext x <;> simp
    rw [this]; exact isFiniteRankLimit_clm_comp _ (isFiniteRankLimit_comp_clm _ (isFiniteRankLimit_of_finiteDimensional_domain _))
  have e : S1.inverse ∘L (((1 : F →L[ℝ] F).prodMap A) ∘L U) =
      ((1 : E →L[ℝ] E).prodMap A) ∘L (S1.inverse ∘L U) := by
    rw [hS1d, inverse_prodMap hS h1i, inverse_one]; ext x <;> simp
  unfold relativeSign
  rw [e, (G.1 _ hP _ hX).2, compactPerturbationSign_one_prodMap n A hA, mul_comm]

end RelativeSignAlgebra

theorem relativeSignCalculus_of_signIsLocallyConstantHom [Fact ApproximableIsClosedIdeal] [Fact SignFiniteRankEqDetSign] [Fact SignIsLocallyConstantHom] : RelativeSignCalculus := by
  intro E _ _ _ F _ _ _
  refine ⟨RelativeSignAlgebra.relativeSign_self, fun S T U hS hT hU h1 h2 => RelativeSignAlgebra.relativeSign_trans_and_symm S T U hS hT hU h1 h2,
    fun S T hS hT h => ⟨RelativeSignAlgebra.eventually_relativeSign_eq S T hS hT h, ?_, ?_, ?_⟩⟩
  · intro E' _ _ _ F' _ _ _ a b; exact RelativeSignAlgebra.relativeSign_conjugate S T hS hT h a b
  · intro E' _ _ _ F' _ _ _ S' T' hS' hT' h'; exact RelativeSignAlgebra.relativeSign_prodMap S T hS hT h S' T' hS' hT' h'
  · intro n A U hA hU hc; exact RelativeSignAlgebra.relativeSign_prodMap_comp S hS n A U hA hU hc

instance instFactRelativeSignCalculus [Fact ApproximableIsClosedIdeal] [Fact SignFiniteRankEqDetSign] [Fact SignIsLocallyConstantHom] :
    Fact RelativeSignCalculus := ⟨relativeSignCalculus_of_signIsLocallyConstantHom⟩

end MonopoleEquations
