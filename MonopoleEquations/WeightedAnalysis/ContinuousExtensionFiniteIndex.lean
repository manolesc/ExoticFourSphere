import MonopoleEquations.WeightedAnalysis.ContinuousExtensionProd
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace FiniteDimensionalScaleProduct
open InnerProductScale NormScaleExtension

variable {S S' Z : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable [Fact ContinuousExtensionProperties] [Fact ProdScaleLaws] [Fact InnerProductSpaceScaleLaws] [Fact SplittingExtendsToCompletedLevel] [Fact IndexCalculus] [Fact IndexStability]
  [Fact ApproximableIsClosedIdeal]
variable (σ : InnerProductScale S) (σ' : InnerProductScale S') (d : ℕ) (Q : (Z × S) →ₗ[ℝ] S')

theorem isFiniteIndex_continuousExtension_prod (hb : ∀ k, σ.IsBoundedLinear σ' (k + d) k (Q ∘ₗ LinearMap.inr ℝ Z S))
    (hF : ∀ k, IsFiniteIndex (σ.continuousExtension σ' (k + d) k (Q ∘ₗ LinearMap.inr ℝ Z S)) ∧
      index (σ.continuousExtension σ' (k + d) k (Q ∘ₗ LinearMap.inr ℝ Z S)) = algebraicIndex (Q ∘ₗ LinearMap.inr ℝ Z S)) (k : ℕ) :
    IsFiniteIndex (((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ).continuousExtension σ' (k + d) k Q) ∧
      index (((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ).continuousExtension σ' (k + d) k Q) =
        algebraicIndex (Q ∘ₗ LinearMap.inr ℝ Z S) + Module.finrank ℝ Z := by
  obtain ⟨e, -, hes⟩ := exists_completedLevel_prod_equiv (Z := Z) σ (k + d)
  rw [continuousExtension_prod_eq_snd_add_fst σ σ' d Q hb k e hes]
  have := finiteDimensional_completedLevel_ofInnerProductSpace (Z := Z) (k + d)
  set A := (InnerProductScale.ofInnerProductSpace Z).continuousExtension σ' (k + d) k (Q ∘ₗ LinearMap.inl ℝ Z S)
  set B := σ.continuousExtension σ' (k + d) k (Q ∘ₗ LinearMap.inr ℝ Z S)
  have hI := (Fact.out : IndexCalculus)
  have hsnd := isFiniteIndex_snd_and_index_eq_finrank (E := (InnerProductScale.ofInnerProductSpace Z).CompletedLevel (k + d)) (F := σ.CompletedLevel (k + d))
  have hBs := (hI _ _ (ContinuousLinearMap.snd ℝ ((InnerProductScale.ofInnerProductSpace Z).CompletedLevel (k + d)) (σ.CompletedLevel (k + d)))).2.2.2.2.1
    (σ'.CompletedLevel k) B hsnd.1 (hF k).1
  have hC := (Fact.out : ApproximableIsClosedIdeal)
  have hAf : IsFiniteRank A := (hC _ _ (σ'.CompletedLevel k)).2.2.2.2.2.2.2.2 A (Or.inl inferInstance)
  have hAc : IsFiniteRankLimit A := (hC _ _ (σ'.CompletedLevel k)).1 A hAf
  have hAfc : IsFiniteRankLimit (A ∘L ContinuousLinearMap.fst ℝ ((InnerProductScale.ofInnerProductSpace Z).CompletedLevel (k + d)) (σ.CompletedLevel (k + d))) :=
    (hC ((InnerProductScale.ofInnerProductSpace Z).CompletedLevel (k + d) × σ.CompletedLevel (k + d)) _ (σ'.CompletedLevel k)).2.2.2.2.2.1 A _ hAc
  have hAk : IsCompactOperator (A ∘L ContinuousLinearMap.fst ℝ ((InnerProductScale.ofInnerProductSpace Z).CompletedLevel (k + d)) (σ.CompletedLevel (k + d))) :=
    (hC _ _ (σ'.CompletedLevel k)).2.2.2.2.2.2.2.1 _ hAfc
  have hsum := ((Fact.out : IndexStability) _ _ _ hBs.1).2.1 _ hAk
  have he := (hI _ _ (e : ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ).CompletedLevel (k + d) →L[ℝ] _)).1 ⟨e, rfl⟩
  have hcomp := (hI _ _ (e : ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ).CompletedLevel (k + d) →L[ℝ] _)).2.2.2.2.1 (σ'.CompletedLevel k) _ he.1 hsum.1
  refine ⟨hcomp.1, ?_⟩
  rw [hcomp.2, he.2, hsum.2, hBs.2, (hF k).2, hsnd.2, finrank_completedLevel_ofInnerProductSpace]
  ring

end FiniteDimensionalScaleProduct
end MonopoleEquations
