import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
import Mathlib
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace CompletedThickeningTransversality
open ContinuousLinearMap

section
variable {X Λ Y H L' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Λ]
  [NormedSpace ℝ Λ] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup L'] [NormedSpace ℝ L']

lemma hasFDerivAt_uncurry_apply (B : X → Λ →L[ℝ] Y) (x : X) (ζ : Λ) (hB : DifferentiableAt ℝ B x) :
    HasFDerivAt (fun z : X × Λ => B z.1 z.2)
      ((fderiv ℝ (fun y => B y ζ) x) ∘L fst ℝ X Λ + B x ∘L snd ℝ X Λ) (x, ζ) := by
  have h1 : HasFDerivAt (fun z : X × Λ => B z.1) (fderiv ℝ B x ∘L fst ℝ X Λ) (x, ζ) :=
    hB.hasFDerivAt.comp (x, ζ) hasFDerivAt_fst
  have h := h1.clm_apply (hasFDerivAt_snd (p := (x, ζ)))
  have h2 := (hB.hasFDerivAt.clm_apply (hasFDerivAt_const ζ x)).fderiv
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun z => ?_
  simp [h2, add_comm]

lemma isClosed_range_prod_of_isFiniteIndex (D1 : X × Λ →L[ℝ] Y) (D2 : X × Λ →L[ℝ] H) (δ : X →L[ℝ] L')
    (hA : IsFiniteIndex ((D1.prod (δ ∘L fst ℝ X Λ)).prod D2)) : IsClosed (Set.range (D1.prod D2)) := by
  set A' := (D1.prod (δ ∘L fst ℝ X Λ)).prod D2 with hA'
  have := hA.finiteDimensional_cokernel
  set q : (Y × L') × H →L[ℝ] Y × H := ((fst ℝ Y L') ∘L (fst ℝ (Y × L') H)).prod (snd ℝ (Y × L') H)
    with hq
  set j : Y × H →L[ℝ] (Y × L') × H := ((fst ℝ Y H).prod 0).prod (snd ℝ Y H) with hj
  set V := A'.range ⊔ LinearMap.ker (q : (Y × L') × H →ₗ[ℝ] Y × H) with hV
  have hVc : IsClosed (V : Set ((Y × L') × H)) :=
    Submodule.isClosed_mono_of_finiteDimensional_quotient hA.isClosed_range le_sup_left
  have hqj : ∀ w, q (j w) = w := fun w => by simp [hq, hj]
  have hqA : ∀ z, q (A' z) = (D1.prod D2) z := fun z => by simp [hq, hA']
  have heq : Set.range (D1.prod D2) = j ⁻¹' (V : Set ((Y × L') × H)) := by
    ext w
    constructor
    · rintro ⟨z, rfl⟩
      refine Submodule.mem_sup.2 ⟨A' z, ⟨z, rfl⟩, j ((D1.prod D2) z) - A' z, ?_, by abel⟩
      rw [LinearMap.mem_ker]
      change q (j ((D1.prod D2) z) - A' z) = 0
      rw [map_sub, hqj, hqA, sub_self]
    · intro hw
      obtain ⟨m, ⟨z, rfl⟩, n, hn, hsum⟩ := Submodule.mem_sup.1 hw
      refine ⟨z, ?_⟩
      have h := congrArg q hsum
      rw [LinearMap.mem_ker] at hn
      change q _ = 0 at hn
      rw [map_add, hn, add_zero, hqj] at h
      rw [← h]
      exact (hqA z).symm
  rw [heq]
  exact hVc.preimage j.continuous

end

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [Fact ApproximableIsClosedIdeal]

lemma isFiniteRankLimit_comp {K : F →L[ℝ] G} (S : E →L[ℝ] F) (h : IsFiniteRankLimit K) : IsFiniteRankLimit (K ∘L S) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.2.1 K S h

lemma isFiniteRankLimit_add {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.1 K K' h h'

lemma isFiniteRankLimit_neg {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (-K) := by
  have := ((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.1 (-1) K h
  rwa [neg_one_smul] at this

lemma isFiniteRankLimit_prod {K : E →L[ℝ] F} {K' : E →L[ℝ] G} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K.prod K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.2.2.1 K K' h h'

lemma isFiniteRankLimit_zero : IsFiniteRankLimit (0 : E →L[ℝ] F) := by
  refine ((Fact.out : ApproximableIsClosedIdeal) E F F).1 0 ?_
  show FiniteDimensional ℝ (LinearMap.range ((0 : E →L[ℝ] F) : E →ₗ[ℝ] F))
  rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
  infer_instance

lemma isCompactOperator_of_isFiniteRankLimit {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsCompactOperator K :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.2.2.2.2.2.1 K h

end

section
variable {X Λ Y H L' : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace Y] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [CompleteSpace L']
  [Fact IndexCalculus] [Fact IndexStability] [Fact ApproximableIsClosedIdeal]

lemma isFiniteIndex_prod_of_isFiniteRankLimit_perturbation (DF : X →L[ℝ] Y) (δ : X →L[ℝ] L') (P : Λ →L[ℝ] H) (B : X →L[ℝ] Y) (E : Λ →L[ℝ] Y)
    (C : X →L[ℝ] H) (hT : IsFiniteIndex (DF.prod δ)) (hP : IsFiniteIndex P) (hB : IsFiniteRankLimit B) (hE : IsFiniteRankLimit E) (hC : IsFiniteRankLimit C) :
    IsFiniteIndex (((DF ∘L fst ℝ X Λ - B ∘L fst ℝ X Λ - E ∘L snd ℝ X Λ).prod (δ ∘L fst ℝ X Λ)).prod
      (C ∘L fst ℝ X Λ + P ∘L snd ℝ X Λ)) := by
  have hI := (((Fact.out : IndexCalculus) X (Y × L') (DF.prod δ)).2.2.2.2.2 Λ H P hT hP).1
  set K : X × Λ →L[ℝ] (Y × L') × H :=
    ((-(B ∘L fst ℝ X Λ) - E ∘L snd ℝ X Λ).prod 0).prod (C ∘L fst ℝ X Λ) with hKdef
  have hK : IsFiniteRankLimit K := by
    refine isFiniteRankLimit_prod (isFiniteRankLimit_prod ?_ isFiniteRankLimit_zero) (isFiniteRankLimit_comp _ hC)
    rw [sub_eq_add_neg]
    exact isFiniteRankLimit_add (isFiniteRankLimit_neg (isFiniteRankLimit_comp _ hB)) (isFiniteRankLimit_neg (isFiniteRankLimit_comp _ hE))
  have h := ((Fact.out : IndexStability) (X × Λ) ((Y × L') × H) _ hI).2.1 K (isCompactOperator_of_isFiniteRankLimit hK)
  convert h.1 using 1
  refine ContinuousLinearMap.ext fun z => ?_
  simp only [hKdef, add_apply, prod_apply, coe_prodMap', Prod.map, comp_apply, sub_apply, neg_apply,
    coe_fst', coe_snd', zero_apply]
  ext <;> simp <;> abel

end
end CompletedThickeningTransversality
end MonopoleEquations
