import MonopoleEquations.ThickenedFiniteIndexSystems.ProdShuffleReferenceOperator
open scoped Topology
open Set
noncomputable section
namespace MonopoleEquations
namespace CompactPerturbationInvertibility
open ContinuousLinearMap

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

lemma one_sub_smul_mem_invertibleCompactPerturbations [Fact ApproximableIsClosedIdeal] (K : E →L[ℝ] E) (hK : IsFiniteRankLimit K) (hKK : ∀ p, K (K p) = 0) (s : ℝ) :
    (1 - s • K) ∈ invertibleCompactPerturbations E := by
  refine ⟨IsInvertible.of_inverse (g := 1 + s • K) ?_ ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun p => ?_
    simp [hKK]
  · refine ContinuousLinearMap.ext fun p => ?_
    simp [hKK]
  · have e : (1 - s • K) - 1 = (-s) • K := by
      refine ContinuousLinearMap.ext fun p => ?_
      simp
    rw [e]; exact isFiniteRankLimit_smul _ hK

lemma compactPerturbationSign_one_sub_of_sq_eq_zero [Fact ApproximableIsClosedIdeal] (K : E →L[ℝ] E) (hK : IsFiniteRankLimit K) (hKK : ∀ p, K (K p) = 0) :
    compactPerturbationSign (1 - K) = 1 := by
  unfold compactPerturbationSign
  rw [if_pos]
  let γ : Path (1 : E →L[ℝ] E) (1 - K) :=
    { toFun := fun s => 1 - (s : ℝ) • K
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  exact ⟨γ, fun s => one_sub_smul_mem_invertibleCompactPerturbations K hK hKK s⟩
end

variable {X Y L L' G Λ H : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L'] [Group G]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  (Θ : EquivariantKernelBundle X Y G Λ H) (𝒢 : ParametrizedGaugeSystem X Y L L' G)

lemma isInvertible_prod_zero {T : X →L[ℝ] Y × L'} (hT : T.IsInvertible) :
    (T.prod (0 : X →L[ℝ] RealCoordinateSpace 0)).IsInvertible := by
  let e0 : (Y × L') ≃L[ℝ] ((Y × L') × RealCoordinateSpace 0) :=
    ContinuousLinearEquiv.equivOfInverse (inl ℝ (Y × L') (RealCoordinateSpace 0)) (fst ℝ (Y × L') (RealCoordinateSpace 0))
      (fun _ => rfl) (fun p => by obtain ⟨a, b⟩ := p; rw [realCoordinateSpace_zero_eq_zero b]; rfl)
  have e : T.prod (0 : X →L[ℝ] RealCoordinateSpace 0) = (e0 : _ →L[ℝ] _) ∘L T := ContinuousLinearMap.ext fun _ => rfl
  rw [e]; exact IsInvertible.comp ⟨e0, rfl⟩ hT

lemma conjugate_prodShuffle_eq_comp {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] ((Y × L') × RealCoordinateSpace 0) × (H × RealCoordinateSpace r)) :
    conjugate (.refl ℝ E) (prodShuffle Y H L' r) B = prodShuffleMap Y H L' r ∘L B := ContinuousLinearMap.ext fun _ => rfl

lemma relativeSign_referenceOperator_eq_mul_ite_det_pos [Fact ApproximableIsClosedIdeal] [Fact SignIsLocallyConstantHom] [Fact SignFiniteRankEqDetSign] [Fact RelativeSignCalculus] {r : ℕ}
    (R : X →L[ℝ] (Y × L') × RealCoordinateSpace 0) (t : ℝ) (x : X) (φ : RealCoordinateSpace r →L[ℝ] Λ) (hR : R.IsInvertible)
    (hC : IsFiniteRankLimit ((𝒢.deformationOperator t x).prod 0 - R)) (hTi : (𝒢.deformationOperator t x).IsInvertible)
    (hDF : ∀ v η, (Θ.toGaugeSystem 𝒢).linearizedEquation t (x, 0) (v, η) = (𝒢.linearizedEquation t x v - Θ.perturbation t x η, Θ.kernelOperator t x η))
    (hQ : ((Θ.kernelOperator t x).prod (Θ.frameCoordinates t φ)).IsInvertible) (hc1 : IsFiniteRankLimit (Θ.perturbation t x))
    (A : RealCoordinateSpace r →L[ℝ] RealCoordinateSpace r) (hA : A.det ≠ 0) :
    relativeSign (Θ.referenceOperator R t x φ) (((Θ.toGaugeSystem 𝒢).deformationOperator t (x, 0)).prod (A ∘L Θ.frameCoordinates t φ ∘L snd ℝ X Λ)) =
      relativeSign R ((𝒢.deformationOperator t x).prod 0) * (if 0 < A.det then 1 else -1) := by
  set Q := (Θ.kernelOperator t x).prod (Θ.frameCoordinates t φ) with hQdef
  set Q' := (Θ.kernelOperator t x).prod (A ∘L Θ.frameCoordinates t φ) with hQ'def
  have hQQ : Q' = ((1 : H →L[ℝ] H).prodMap A) ∘L Q := ContinuousLinearMap.ext fun _ => rfl
  have hAm := one_prodMap_mem_and_compactPerturbationSign_eq (F := H) A hA
  have hQ' : Q'.IsInvertible := by rw [hQQ]; exact hAm.1.1.comp hQ
  have hCQ : IsFiniteRankLimit (Q' - Q) := by
    refine isFiniteRankLimit_of_eq (isFiniteRankLimit_comp_right Q hAm.1.2) ?_
    rw [hQQ]; refine ContinuousLinearMap.ext fun p => ?_
    simp
  have hT0 := isInvertible_prod_zero hTi
  set M0 := conjugate (.refl ℝ (X × Λ)) (prodShuffle Y H L' r) (((𝒢.deformationOperator t x).prod 0).prodMap Q') with hM0def
  have hM0 : M0.IsInvertible := isInvertible_conjugate _ _ (isInvertible_prodMap hT0 hQ')
  have href := referenceOperator_eq_conjugate Θ R t x φ
  have hrefi : (Θ.referenceOperator R t x φ).IsInvertible := isInvertible_referenceOperator Θ hR hQ
  have h1 : relativeSign (Θ.referenceOperator R t x φ) M0 = relativeSign R ((𝒢.deformationOperator t x).prod 0) * relativeSign Q Q' := by
    rw [href]; exact relativeSign_conjugate_prodMap_eq_mul hR hT0 hQ hQ' hC hCQ
  have h2 : relativeSign Q Q' = if 0 < A.det then 1 else -1 := by
    obtain ⟨eQ, heQ⟩ := hQ
    rw [hQQ, ← heQ, relativeSign_comp_left eQ hAm.1]; exact hAm.2
  set Ti := (𝒢.deformationOperator t x).inverse
  set K : (X × Λ) →L[ℝ] (X × Λ) :=
    inl ℝ X Λ ∘L (Ti ∘L (inl ℝ Y L' ∘L (Θ.perturbation t x ∘L snd ℝ X Λ))) with hKdef
  have hK : IsFiniteRankLimit K :=
    isFiniteRankLimit_comp_left _ (isFiniteRankLimit_comp_left _ (isFiniteRankLimit_comp_left _ (isFiniteRankLimit_comp_right _ hc1)))
  have hKK : ∀ p, K (K p) = 0 := fun p => by simp [K, Prod.mk_zero_zero]
  have hw : ∀ η, 𝒢.deformationOperator t x (Ti (Θ.perturbation t x η, 0)) = (Θ.perturbation t x η, 0) := fun η =>
    hTi.self_apply_inverse _
  have hw1 : ∀ η, 𝒢.linearizedEquation t x (Ti (Θ.perturbation t x η, 0)) = Θ.perturbation t x η := fun η => congrArg Prod.fst (hw η)
  have hw2 : ∀ η, 𝒢.gaugeFixing t x (Ti (Θ.perturbation t x η, 0)) = 0 := fun η => congrArg Prod.snd (hw η)
  have hMN : ((Θ.toGaugeSystem 𝒢).deformationOperator t (x, 0)).prod (A ∘L Θ.frameCoordinates t φ ∘L snd ℝ X Λ) = M0 ∘L (1 - K) := by
    refine ContinuousLinearMap.ext fun p => ?_
    obtain ⟨v, η⟩ := p
    have hT : (Θ.toGaugeSystem 𝒢).deformationOperator t (x, 0) = ((Θ.toGaugeSystem 𝒢).linearizedEquation t (x, 0)).prod (𝒢.gaugeFixing t x ∘L fst ℝ X Λ) := rfl
    rw [hT]
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_ <;>
      simp [hDF, K, M0, conjugate_prodShuffle_eq_comp, prodShuffleMap_apply, Q', ParametrizedGaugeSystem.deformationOperator, hw1, hw2]
  have hN := one_sub_smul_mem_invertibleCompactPerturbations K hK hKK 1
  rw [one_smul] at hN
  have hMi : (((Θ.toGaugeSystem 𝒢).deformationOperator t (x, 0)).prod (A ∘L Θ.frameCoordinates t φ ∘L snd ℝ X Λ)).IsInvertible := by
    rw [hMN]; exact hM0.comp hN.1
  have hCM0 : IsFiniteRankLimit (M0 - Θ.referenceOperator R t x φ) := by
    refine isFiniteRankLimit_of_eq (isFiniteRankLimit_comp_left (prodShuffleMap Y H L' r) (isFiniteRankLimit_prodMap hC hCQ)) ?_
    rw [href]; refine ContinuousLinearMap.ext fun p => ?_
    refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) ?_) ?_ <;> simp [M0, conjugate_prodShuffle_eq_comp, prodShuffleMap_apply, Q, Q']
  have hCM : IsFiniteRankLimit (((Θ.toGaugeSystem 𝒢).deformationOperator t (x, 0)).prod (A ∘L Θ.frameCoordinates t φ ∘L snd ℝ X Λ) - Θ.referenceOperator R t x φ) := by
    have e : ((Θ.toGaugeSystem 𝒢).deformationOperator t (x, 0)).prod (A ∘L Θ.frameCoordinates t φ ∘L snd ℝ X Λ) - Θ.referenceOperator R t x φ =
        -(M0 ∘L K) + (M0 - Θ.referenceOperator R t x φ) := by
      rw [hMN]; refine ContinuousLinearMap.ext fun p => ?_
      simp
      abel
    rw [e]; exact isFiniteRankLimit_add (isFiniteRankLimit_neg (isFiniteRankLimit_comp_left _ hK)) hCM0
  have h3 : relativeSign M0 (((Θ.toGaugeSystem 𝒢).deformationOperator t (x, 0)).prod (A ∘L Θ.frameCoordinates t φ ∘L snd ℝ X Λ)) = 1 := by
    obtain ⟨e0, he0⟩ := hM0
    rw [hMN, ← he0]
    unfold relativeSign
    rw [inverse_equiv]
    have : (e0.symm : (((Y × H) × L') × RealCoordinateSpace r) →L[ℝ] (X × Λ)) ∘L
        ((e0 : (X × Λ) →L[ℝ] (((Y × H) × L') × RealCoordinateSpace r)) ∘L (1 - K)) = 1 - K := by
      refine ContinuousLinearMap.ext fun p => ?_
      simp
    rw [this]; exact compactPerturbationSign_one_sub_of_sq_eq_zero K hK hKK
  have h4 := ((Fact.out : RelativeSignCalculus) (X × Λ) (((Y × H) × L') × RealCoordinateSpace r)).2.1 _ _ _ hrefi hM0 hMi hCM0 hCM
  rw [h4.1, h3, mul_one, h1, h2]

end CompactPerturbationInvertibility
end MonopoleEquations
