import MonopoleEquations.ThickenedFiniteIndexSystems.CompactPerturbationInvertibility
open scoped Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace CompactPerturbationInvertibility
open ContinuousLinearMap

section
variable (Y H L' : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup H]
  [NormedSpace ℝ H] [NormedAddCommGroup L'] [NormedSpace ℝ L'] (r : ℕ)

def prodShuffleMap : (((Y × L') × RealCoordinateSpace 0) × (H × RealCoordinateSpace r)) →L[ℝ] (((Y × H) × L') × RealCoordinateSpace r) :=
  (((fst ℝ Y L' ∘L fst ℝ _ _ ∘L fst ℝ _ _).prod (fst ℝ H (RealCoordinateSpace r) ∘L snd ℝ _ _)).prod
    (snd ℝ Y L' ∘L fst ℝ _ _ ∘L fst ℝ _ _)).prod (snd ℝ H (RealCoordinateSpace r) ∘L snd ℝ _ _)

def prodShuffleInvMap : (((Y × H) × L') × RealCoordinateSpace r) →L[ℝ] (((Y × L') × RealCoordinateSpace 0) × (H × RealCoordinateSpace r)) :=
  (((fst ℝ Y H ∘L fst ℝ _ _ ∘L fst ℝ _ _).prod (snd ℝ _ L' ∘L fst ℝ _ _)).prod 0).prod
    ((snd ℝ Y H ∘L fst ℝ _ _ ∘L fst ℝ _ _).prod (snd ℝ _ _))

lemma prodShuffleMap_apply (p : ((Y × L') × RealCoordinateSpace 0) × (H × RealCoordinateSpace r)) :
    prodShuffleMap Y H L' r p = (((p.1.1.1, p.2.1), p.1.1.2), p.2.2) := rfl

lemma prodShuffleInvMap_apply (q : ((Y × H) × L') × RealCoordinateSpace r) :
    prodShuffleInvMap Y H L' r q = (((q.1.1.1, q.1.2), 0), (q.1.1.2, q.2)) := rfl

lemma realCoordinateSpace_zero_eq_zero (z : RealCoordinateSpace 0) : z = 0 := by ext i; exact i.elim0

def prodShuffle : (((Y × L') × RealCoordinateSpace 0) × (H × RealCoordinateSpace r)) ≃L[ℝ] (((Y × H) × L') × RealCoordinateSpace r) :=
  ContinuousLinearEquiv.equivOfInverse (prodShuffleMap Y H L' r) (prodShuffleInvMap Y H L' r)
    (fun p => by
      obtain ⟨⟨⟨a, b⟩, c⟩, d, e⟩ := p
      rw [prodShuffleMap_apply, prodShuffleInvMap_apply, realCoordinateSpace_zero_eq_zero c])
    (fun q => rfl)

lemma coe_prodShuffle : (prodShuffle Y H L' r : _ →L[ℝ] _) = prodShuffleMap Y H L' r := rfl
end

variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  (Θ : EquivariantKernelBundle X Y G Λ H) (𝒢 : ParametrizedGaugeSystem X Y L L' G)

lemma referenceOperator_eq_conjugate {r : ℕ} (S : X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (t : ℝ) (x : X) (φ : RealCoordinateSpace r →L[ℝ] Λ) :
    Θ.referenceOperator S t x φ = conjugate (.refl ℝ (X × Λ)) (prodShuffle Y H L' r)
      (S.prodMap ((Θ.kernelOperator t x).prod (Θ.frameCoordinates t φ))) :=
  ContinuousLinearMap.ext fun _ => rfl

lemma referenceOperator_eq_prodShuffleMap_comp {r : ℕ} (S : X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (t : ℝ) (x : X) (φ : RealCoordinateSpace r →L[ℝ] Λ) :
    Θ.referenceOperator S t x φ = prodShuffleMap Y H L' r ∘L (S.prodMap ((Θ.kernelOperator t x).prod (Θ.frameCoordinates t φ))) :=
  ContinuousLinearMap.ext fun _ => rfl

lemma isInvertible_prodMap {E1 F1 E2 F2 : Type} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
    [NormedAddCommGroup F1] [NormedSpace ℝ F1] [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    [NormedAddCommGroup F2] [NormedSpace ℝ F2] {S : E1 →L[ℝ] F1} {S' : E2 →L[ℝ] F2}
    (hS : S.IsInvertible) (hS' : S'.IsInvertible) : (S.prodMap S').IsInvertible := by
  obtain ⟨e, rfl⟩ := hS; obtain ⟨e', rfl⟩ := hS'
  exact ⟨e.prodCongr e', rfl⟩

lemma isInvertible_conjugate {E1 F1 E2 F2 : Type} [NormedAddCommGroup E1] [NormedSpace ℝ E1]
    [NormedAddCommGroup F1] [NormedSpace ℝ F1] [NormedAddCommGroup E2] [NormedSpace ℝ E2]
    [NormedAddCommGroup F2] [NormedSpace ℝ F2] (a : E1 ≃L[ℝ] E2) (b : F1 ≃L[ℝ] F2)
    {S : E1 →L[ℝ] F1} (hS : S.IsInvertible) : (conjugate a b S).IsInvertible := by
  obtain ⟨e, rfl⟩ := hS
  exact ⟨(a.symm.trans e).trans b, rfl⟩

lemma isInvertible_referenceOperator {r : ℕ} {S : X →L[ℝ] (Y × L') × RealCoordinateSpace 0} {t : ℝ} {x : X} {φ : RealCoordinateSpace r →L[ℝ] Λ}
    (hS : S.IsInvertible) (hQ : ((Θ.kernelOperator t x).prod (Θ.frameCoordinates t φ)).IsInvertible) :
    (Θ.referenceOperator S t x φ).IsInvertible := by
  rw [referenceOperator_eq_conjugate]; exact isInvertible_conjugate _ _ (isInvertible_prodMap hS hQ)

lemma relativeSign_conjugate_prodMap_eq_mul [Fact ApproximableIsClosedIdeal] [Fact RelativeSignCalculus] {r : ℕ} {S S' : X →L[ℝ] (Y × L') × RealCoordinateSpace 0}
    {Q Q' : Λ →L[ℝ] H × RealCoordinateSpace r} (hS : S.IsInvertible) (hS' : S'.IsInvertible)
    (hQ : Q.IsInvertible) (hQ' : Q'.IsInvertible) (hC : IsFiniteRankLimit (S' - S)) (hCQ : IsFiniteRankLimit (Q' - Q)) :
    relativeSign (conjugate (.refl ℝ (X × Λ)) (prodShuffle Y H L' r) (S.prodMap Q))
      (conjugate (.refl ℝ (X × Λ)) (prodShuffle Y H L' r) (S'.prodMap Q')) = relativeSign S S' * relativeSign Q Q' := by
  have hR := (Fact.out : RelativeSignCalculus) X ((Y × L') × RealCoordinateSpace 0)
  have hP := hR.2.2 S S' hS hS' hC
  have hSQ := isInvertible_prodMap hS hQ
  have hSQ' := isInvertible_prodMap hS' hQ'
  have hfin : IsFiniteRankLimit (S'.prodMap Q' - S.prodMap Q) := by
    refine isFiniteRankLimit_of_eq (isFiniteRankLimit_prodMap hC hCQ) ?_
    exact ContinuousLinearMap.ext fun p => by ext <;> simp
  have h2 := ((Fact.out : RelativeSignCalculus) (X × Λ) (((Y × L') × RealCoordinateSpace 0) × (H × RealCoordinateSpace r))).2.2 _ _ hSQ hSQ' hfin
  rw [h2.2.1 (X × Λ) (((Y × H) × L') × RealCoordinateSpace r)]
  exact hP.2.2.1 Λ (H × RealCoordinateSpace r) Q Q' hQ hQ' hCQ

lemma relativeSign_referenceOperator_comp_unitary [Fact ApproximableIsClosedIdeal] [Fact SignIsLocallyConstantHom] [Fact SignFiniteRankEqDetSign] {r : ℕ} (S : X →L[ℝ] (Y × L') × RealCoordinateSpace 0)
    (t : ℝ) (x : X) (φ : RealCoordinateSpace r →L[ℝ] Λ) {k : StandardInnerSpaceEnd r} (hk : k ∈ unitary (StandardInnerSpaceEnd r))
    (hco : Θ.frameCoordinates t (φ ∘L k) = star k ∘L Θ.frameCoordinates t φ) (hinv : (Θ.referenceOperator S t x (φ ∘L k)).IsInvertible) :
    IsFiniteRankLimit (Θ.referenceOperator S t x (φ ∘L k) - Θ.referenceOperator S t x φ) ∧
    relativeSign (Θ.referenceOperator S t x (φ ∘L k)) (Θ.referenceOperator S t x φ) = if 0 < k.det then 1 else -1 := by
  have hks : ∀ y, k (star k y) = y := fun y => by
    simpa using congrArg (fun f : StandardInnerSpaceEnd r => f y) (Unitary.mul_star_self_of_mem hk)
  have hrel : Θ.referenceOperator S t x φ = ((1 : ((Y × H) × L') →L[ℝ] ((Y × H) × L')).prodMap k) ∘L
      Θ.referenceOperator S t x (φ ∘L k) := by
    refine ContinuousLinearMap.ext fun p => ?_
    simp [EquivariantKernelBundle.referenceOperator, hco, hks]
  refine ⟨?_, ?_⟩
  · refine isFiniteRankLimit_of_eq (isFiniteRankLimit_comp_right (Θ.referenceOperator S t x (φ ∘L k))
      (isFiniteRankLimit_prodMap (isFiniteRankLimit_zero (E := (Y × H) × L') (F := (Y × H) × L')) (isFiniteRankLimit_of_finiteDimensional (1 - k)))) ?_
    rw [hrel]
    refine ContinuousLinearMap.ext fun p => ?_
    ext <;> simp
  · obtain ⟨e, he⟩ := hinv
    rw [hrel, ← he, relativeSign_comp_left e (one_prodMap_mem_and_compactPerturbationSign_eq k (det_ne_zero_of_mem_unitary hk)).1]
    exact (one_prodMap_mem_and_compactPerturbationSign_eq k (det_ne_zero_of_mem_unitary hk)).2

end CompactPerturbationInvertibility
end MonopoleEquations
