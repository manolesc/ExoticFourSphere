import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexSurjectivityCriterion
open scoped Topology
noncomputable section
namespace MonopoleEquations
namespace AugmentedLinearizationSurjectivity

section
variable [Fact ApproximableIsClosedIdeal] {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [CompleteSpace G]

lemma isFiniteRankLimit_add {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K + K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.1 K K' h h'

lemma isFiniteRankLimit_smul (c : ℝ) {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (c • K) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.1 c K h

lemma isFiniteRankLimit_neg {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsFiniteRankLimit (-K) := by
  have := isFiniteRankLimit_smul (-1) h; simpa using this

lemma isFiniteRankLimit_sub {K K' : E →L[ℝ] F} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K - K') := by
  rw [sub_eq_add_neg]; exact isFiniteRankLimit_add h (isFiniteRankLimit_neg h')

lemma isFiniteRankLimit_comp {K : F →L[ℝ] G} (h : IsFiniteRankLimit K) (S : E →L[ℝ] F) : IsFiniteRankLimit (K ∘L S) :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.2.1 K S h

lemma isFiniteRankLimit_prod {K : E →L[ℝ] F} {K' : E →L[ℝ] G} (h : IsFiniteRankLimit K) (h' : IsFiniteRankLimit K') : IsFiniteRankLimit (K.prod K') :=
  ((Fact.out : ApproximableIsClosedIdeal) E F G).2.2.2.2.2.2.1 K K' h h'

lemma isFiniteRankLimit_of_finiteDimensional [FiniteDimensional ℝ F] (K : E →L[ℝ] F) : IsFiniteRankLimit K :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).1 K (((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.2.2.2.2.2.2 K (Or.inr inferInstance))

lemma isFiniteRankLimit_zero : IsFiniteRankLimit (0 : E →L[ℝ] F) :=
  by
  have h : (0 : E →L[ℝ] F).range = ⊥ := by ext x; simp [eq_comm]
  refine ((Fact.out : ApproximableIsClosedIdeal) E F F).1 0 ?_
  unfold IsFiniteRank; rw [h]; infer_instance

lemma isCompactOperator_of_isFiniteRankLimit {K : E →L[ℝ] F} (h : IsFiniteRankLimit K) : IsCompactOperator K :=
  ((Fact.out : ApproximableIsClosedIdeal) E F F).2.2.2.2.2.2.2.1 K h
end

section
variable {X Λ Y Q H L : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace Y] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [CompleteSpace Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [CompleteSpace L]

def linearization (a b : X →L[ℝ] Y) (B0 : Λ →L[ℝ] Y) (c : X →L[ℝ] Q) (E : Λ →L[ℝ] Q) (d : X →L[ℝ] H)
    (P0 : Λ →L[ℝ] H) : X × Λ →L[ℝ] (Y × Q) × H :=
  (((a - b) ∘L ContinuousLinearMap.fst ℝ X Λ - B0 ∘L ContinuousLinearMap.snd ℝ X Λ).prod
    (c ∘L ContinuousLinearMap.fst ℝ X Λ - E ∘L ContinuousLinearMap.snd ℝ X Λ)).prod
    (d ∘L ContinuousLinearMap.fst ℝ X Λ + P0 ∘L ContinuousLinearMap.snd ℝ X Λ)

lemma linearization_apply (a b : X →L[ℝ] Y) (B0 : Λ →L[ℝ] Y) (c : X →L[ℝ] Q) (E : Λ →L[ℝ] Q) (d : X →L[ℝ] H)
    (P0 : Λ →L[ℝ] H) (v : X) (η : Λ) :
    linearization a b B0 c E d P0 (v, η) = ((a v - b v - B0 η, c v - E η), d v + P0 η) := by
  simp [linearization]

def inclSwapFactors : (Y × L) × H →L[ℝ] ((Y × Q) × H) × L :=
  (((ContinuousLinearMap.fst ℝ Y L ∘L ContinuousLinearMap.fst ℝ (Y × L) H).prod 0).prod
    (ContinuousLinearMap.snd ℝ (Y × L) H)).prod
    (ContinuousLinearMap.snd ℝ Y L ∘L ContinuousLinearMap.fst ℝ (Y × L) H)

lemma isFiniteIndex_inclSwapFactors : IsFiniteIndex (inclSwapFactors : (Y × L) × H →L[ℝ] ((Y × Q) × H) × L) := by
  refine isFiniteIndex_of_injective_of_finite_complement inclSwapFactors ((((0 : Q →L[ℝ] Y).prod (ContinuousLinearMap.id ℝ Q)).prod 0).prod 0)
    (ContinuousLinearMap.snd ℝ Y Q ∘L ContinuousLinearMap.fst ℝ (Y × Q) H ∘L
      ContinuousLinearMap.fst ℝ ((Y × Q) × H) L) ?_ ?_ ?_
  · rintro ⟨⟨y, l⟩, h⟩ ⟨⟨y', l'⟩, h'⟩ he
    simp only [inclSwapFactors, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', zero_apply,
      Prod.mk.injEq] at he
    obtain ⟨⟨⟨h1, -⟩, h2⟩, h3⟩ := he
    simp [h1, h2, h3]
  · intro v
    constructor
    · rintro ⟨w, rfl⟩; simp [inclSwapFactors]
    · intro hv
      refine ⟨((v.1.1.1, v.2), v.1.2), ?_⟩
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd'] at hv
      simp [inclSwapFactors, ← hv]
  · intro v
    refine ⟨((v.1.1.1, v.2), v.1.2), v.1.1.2, ?_⟩
    simp [inclSwapFactors]

variable [Fact IndexCalculus] [Fact IndexStability] [Fact ApproximableIsClosedIdeal]

lemma isFiniteIndex_linearization_prod_comp_fst (a b : X →L[ℝ] Y) (B0 : Λ →L[ℝ] Y) (c : X →L[ℝ] Q) (E : Λ →L[ℝ] Q) (d : X →L[ℝ] H)
    (P0 : Λ →L[ℝ] H) (δ : X →L[ℝ] L) (hT : IsFiniteIndex (a.prod δ)) (hP : IsFiniteIndex P0) (hb : IsFiniteRankLimit b)
    (hB : IsFiniteRankLimit B0) (hd : IsFiniteRankLimit d) :
    IsFiniteIndex ((linearization a b B0 c E d P0).prod (δ ∘L ContinuousLinearMap.fst ℝ X Λ)) := by
  have hM := (((Fact.out : IndexCalculus) X (Y × L) (a.prod δ)).2.2.2.2.2 Λ H P0 hT hP).1
  have hF0 := (((Fact.out : IndexCalculus) (X × Λ) ((Y × L) × H) ((a.prod δ).prodMap P0)).2.2.2.2.1
    (((Y × Q) × H) × L) inclSwapFactors hM isFiniteIndex_inclSwapFactors).1
  let K : X × Λ →L[ℝ] ((Y × Q) × H) × L :=
    ((((-b) ∘L ContinuousLinearMap.fst ℝ X Λ - B0 ∘L ContinuousLinearMap.snd ℝ X Λ).prod
      (c ∘L ContinuousLinearMap.fst ℝ X Λ - E ∘L ContinuousLinearMap.snd ℝ X Λ)).prod
      (d ∘L ContinuousLinearMap.fst ℝ X Λ)).prod 0
  have hK : IsFiniteRankLimit K :=
    isFiniteRankLimit_prod (isFiniteRankLimit_prod (isFiniteRankLimit_prod (isFiniteRankLimit_sub (isFiniteRankLimit_comp (isFiniteRankLimit_neg hb) _) (isFiniteRankLimit_comp hB _)) (isFiniteRankLimit_of_finiteDimensional _))
      (isFiniteRankLimit_comp hd _)) isFiniteRankLimit_zero
  have he : (linearization a b B0 c E d P0).prod (δ ∘L ContinuousLinearMap.fst ℝ X Λ) =
      inclSwapFactors ∘L ((a.prod δ).prodMap P0) + K := by
    refine ContinuousLinearMap.ext fun z => ?_
    simp [linearization, inclSwapFactors, K]
    constructor <;> abel
  rw [he]
  exact (((Fact.out : IndexStability) _ _ _ hF0).2.1 K (isCompactOperator_of_isFiniteRankLimit hK)).1

lemma surjective_linearization_of_dense_subset_range (a b : X →L[ℝ] Y) (B0 : Λ →L[ℝ] Y) (c : X →L[ℝ] Q) (E : Λ →L[ℝ] Q) (d : X →L[ℝ] H)
    (P0 : Λ →L[ℝ] H) (δ : X →L[ℝ] L) (hT : IsFiniteIndex (a.prod δ)) (hP : IsFiniteIndex P0) (hb : IsFiniteRankLimit b)
    (hB : IsFiniteRankLimit B0) (hd : IsFiniteRankLimit d) (S : Set ((Y × Q) × H)) (hS : Dense S)
    (hsub : S ⊆ (linearization a b B0 c E d P0).range) : Function.Surjective (linearization a b B0 c E d P0) :=
  surjective_of_isFiniteIndex_prod_of_dense_subset_range _ _ (isFiniteIndex_linearization_prod_comp_fst a b B0 c E d P0 δ hT hP hb hB hd) S hS hsub

end
end AugmentedLinearizationSurjectivity
end MonopoleEquations
