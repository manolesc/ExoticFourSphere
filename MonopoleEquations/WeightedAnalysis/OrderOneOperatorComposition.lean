import MonopoleEquations.WeightedAnalysis.OrderOneOperatorIndexAdjoint
noncomputable section
namespace MonopoleEquations
namespace OrderOneOperatorIndex
open InnerProductScale

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem isOrderOne_comp_of_isOrderZero_isOrderOne [Fact OperatorPathLaws] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''}
    {P : S →ₗ[ℝ] S'} {R : S' →ₗ[ℝ] S''} (hP : σ.IsBoundedOfDegreeZero σ' P) (hR : σ'.IsOrderOne σ'' R) : σ.IsOrderOne σ'' (R ∘ₗ P) :=
  (((Fact.out : OperatorPathLaws) S σ S' σ').2.2.2.2.2.2 S'' σ'').2.1 P R |>.2.2 hP hR

theorem isOrderOne_comp_of_isOrderOne_isOrderZero [Fact OperatorPathLaws] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {σ'' : InnerProductScale S''}
    {P : S →ₗ[ℝ] S'} {R : S' →ₗ[ℝ] S''} (hP : σ.IsOrderOne σ' P) (hR : σ'.IsBoundedOfDegreeZero σ'' R) : σ.IsOrderOne σ'' (R ∘ₗ P) :=
  (((Fact.out : OperatorPathLaws) S σ S' σ').2.2.2.2.2.2 S'' σ'').2.1 P R |>.2.1 hP hR

theorem isOrderOne_add [Fact OperatorPathLaws] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {P P' : S →ₗ[ℝ] S'}
    (hP : σ.IsOrderOne σ' P) (hP' : σ.IsOrderOne σ' P') : σ.IsOrderOne σ' (P + P') := by
  have := (((Fact.out : OperatorPathLaws) S σ S' σ').2.2.1 P P' 1).2 hP hP' |>.1
  simpa using this

theorem isOrderOne_neg [Fact OperatorPathLaws] {σ : InnerProductScale S} {σ' : InnerProductScale S'} {P : S →ₗ[ℝ] S'}
    (hP : σ.IsOrderOne σ' P) : σ.IsOrderOne σ' (-P) := by
  have h0 : σ.IsOrderOne σ' 0 := fun k => ((Fact.out : OperatorPathLaws) S σ S' σ').1 (k + 1) k
  have := (((Fact.out : OperatorPathLaws) S σ S' σ').2.2.1 0 P 1).2 h0 hP |>.2
  simpa using this
end

theorem blockDiagonal_hasEllipticRegularity_and_index_add [Fact HypoellipticLowerOrderPerturbation] [Fact RegularityIndexBlockDiagonal] [Fact OperatorPathLaws]
    {S S₁ S₂ R R₁ R₂ : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S₁] [Module ℝ S₁]
    [AddCommGroup S₂] [Module ℝ S₂] [AddCommGroup R] [Module ℝ R] [AddCommGroup R₁] [Module ℝ R₁]
    [AddCommGroup R₂] [Module ℝ R₂]
    (σ : InnerProductScale S) (σ₁ : InnerProductScale S₁) (σ₂ : InnerProductScale S₂) (τ : InnerProductScale R) (τ₁ : InnerProductScale R₁) (τ₂ : InnerProductScale R₂)
    {p₁ : S →ₗ[ℝ] S₁} {p₂ : S →ₗ[ℝ] S₂} {i₁ : S₁ →ₗ[ℝ] S} {i₂ : S₂ →ₗ[ℝ] S}
    {q₁ : R →ₗ[ℝ] R₁} {q₂ : R →ₗ[ℝ] R₂} {j₁ : R₁ →ₗ[ℝ] R} {j₂ : R₂ →ₗ[ℝ] R}
    (hσ : σ.IsAdmissible) (hσ₁ : σ₁.IsAdmissible) (hσ₂ : σ₂.IsAdmissible) (hτ : τ.IsAdmissible) (hτ₁ : τ₁.IsAdmissible) (hτ₂ : τ₂.IsAdmissible)
    (hs : OrthogonalSplitting σ σ₁ σ₂ p₁ p₂ i₁ i₂) (ht : OrthogonalSplitting τ τ₁ τ₂ q₁ q₂ j₁ j₂)
    (P : S →ₗ[ℝ] R) (hP : HasEllipticRegularity σ τ 2 P)
    (h12 : σ₂.IsOrderOne τ₁ (q₁ ∘ₗ P ∘ₗ i₂)) (h21 : σ₁.IsOrderOne τ₂ (q₂ ∘ₗ P ∘ₗ i₁)) :
    HasEllipticRegularity σ₁ τ₁ 2 (q₁ ∘ₗ P ∘ₗ i₁) ∧ HasEllipticRegularity σ₂ τ₂ 2 (q₂ ∘ₗ P ∘ₗ i₂) ∧
      algebraicIndex P = algebraicIndex (q₁ ∘ₗ P ∘ₗ i₁) + algebraicIndex (q₂ ∘ₗ P ∘ₗ i₂) := by
  set A := q₁ ∘ₗ P ∘ₗ i₁ with hA
  set B := q₂ ∘ₗ P ∘ₗ i₂ with hB
  set K := j₁ ∘ₗ (q₁ ∘ₗ P ∘ₗ i₂) ∘ₗ p₂ + j₂ ∘ₗ (q₂ ∘ₗ P ∘ₗ i₁) ∘ₗ p₁ with hK
  have hPK : P + -K = j₁ ∘ₗ A ∘ₗ p₁ + j₂ ∘ₗ B ∘ₗ p₂ := by
    ext u
    have e1 := ht.incl_proj_add_incl_proj (P u)
    have e2 := hs.incl_proj_add_incl_proj u
    simp only [hA, hB, hK, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.comp_apply]
    calc P u + -(j₁ (q₁ (P (i₂ (p₂ u)))) + j₂ (q₂ (P (i₁ (p₁ u)))))
        = j₁ (q₁ (P u)) + j₂ (q₂ (P u)) + -(j₁ (q₁ (P (i₂ (p₂ u)))) + j₂ (q₂ (P (i₁ (p₁ u))))) := by
          rw [e1]
      _ = j₁ (q₁ (P (i₁ (p₁ u) + i₂ (p₂ u)))) + j₂ (q₂ (P (i₁ (p₁ u) + i₂ (p₂ u)))) +
            -(j₁ (q₁ (P (i₂ (p₂ u)))) + j₂ (q₂ (P (i₁ (p₁ u))))) := by rw [e2]
      _ = j₁ (q₁ (P (i₁ (p₁ u)))) + j₂ (q₂ (P (i₂ (p₂ u)))) := by
          simp only [map_add]; abel
  have hKb : σ.IsOrderOne τ (-K) := by
    apply isOrderOne_neg
    apply isOrderOne_add
    · exact isOrderOne_comp_of_isOrderOne_isOrderZero (isOrderOne_comp_of_isOrderZero_isOrderOne (fun k => hs.isOrderZeroWithAdjoint_right.adjoint_bounded k) h12) (fun k => ht.isOrderZeroWithAdjoint_left.bounded k)
    · exact isOrderOne_comp_of_isOrderOne_isOrderZero (isOrderOne_comp_of_isOrderZero_isOrderOne (fun k => hs.isOrderZeroWithAdjoint_left.adjoint_bounded k) h21) (fun k => ht.isOrderZeroWithAdjoint_right.bounded k)
  obtain ⟨hD, hDi, -⟩ := (Fact.out : HypoellipticLowerOrderPerturbation) S σ R τ 1 P (-K) hσ hτ hP hKb
  rw [hPK] at hD hDi
  obtain ⟨hiff, hind⟩ := (Fact.out : RegularityIndexBlockDiagonal) S σ S₁ σ₁ S₂ σ₂ R τ R₁ τ₁ R₂ τ₂ p₁ p₂ i₁ i₂ q₁ q₂ j₁ j₂
    2 A B hσ hσ₁ hσ₂ hτ hτ₁ hτ₂ hs ht
  obtain ⟨h1, h2⟩ := hiff.1 hD
  exact ⟨h1, h2, by rw [← hDi, hind h1 h2]⟩

end OrderOneOperatorIndex
end MonopoleEquations
