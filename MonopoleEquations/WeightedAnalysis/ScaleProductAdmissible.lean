import MonopoleEquations.WeightedAnalysis.CompletedLevelFiniteDimensional
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace FiniteDimensionalScaleProduct
open InnerProductScale NormScaleExtension

variable {S S' Z : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable [Fact ContinuousExtensionProperties] [Fact ProdScaleLaws] [Fact InnerProductSpaceScaleLaws] [Fact SplittingExtendsToCompletedLevel]
variable (σ : InnerProductScale S) (σ' : InnerProductScale S') (d : ℕ) (Q : (Z × S) →ₗ[ℝ] S')

theorem orthogonalSplitting_prod_ofInnerProductSpace : OrthogonalSplitting ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ) (InnerProductScale.ofInnerProductSpace Z) σ (LinearMap.fst ℝ Z S)
    (LinearMap.snd ℝ Z S) (LinearMap.inl ℝ Z S) (LinearMap.inr ℝ Z S) :=
  ((Fact.out : ProdScaleLaws) Z (InnerProductScale.ofInnerProductSpace Z) S σ).2.2.2.1

theorem isAdmissible_prod_ofInnerProductSpace (hσ : σ.IsAdmissible) : ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ).IsAdmissible :=
  ((Fact.out : ProdScaleLaws) Z (InnerProductScale.ofInnerProductSpace Z) S σ).2.2.1 ((Fact.out : InnerProductSpaceScaleLaws) Z).1 hσ

theorem isBoundedLinear_prod_of_isBoundedLinear_comp_inr (hb : ∀ k, σ.IsBoundedLinear σ' (k + d) k (Q ∘ₗ LinearMap.inr ℝ Z S)) (k : ℕ) :
    ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ).IsBoundedLinear σ' (k + d) k Q :=
  (((Fact.out : ProdScaleLaws) Z (InnerProductScale.ofInnerProductSpace Z) S σ).2.2.2.2 S' σ' (k + d) k).1 Q
    ((((Fact.out : InnerProductSpaceScaleLaws) Z).2.2 S' σ').1 _ _ _) (hb k)

theorem exists_completedLevel_prod_equiv (j : ℕ) : ∃ e : ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ).CompletedLevel j ≃L[ℝ] ((InnerProductScale.ofInnerProductSpace Z).CompletedLevel j × σ.CompletedLevel j),
    (∀ x, e x = (((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ).continuousExtension (InnerProductScale.ofInnerProductSpace Z) j j (LinearMap.fst ℝ Z S) x,
      ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ).continuousExtension σ j j (LinearMap.snd ℝ Z S) x)) ∧
    ∀ y z, e.symm (y, z) = (InnerProductScale.ofInnerProductSpace Z).continuousExtension ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ) j j (LinearMap.inl ℝ Z S) y +
      σ.continuousExtension ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ) j j (LinearMap.inr ℝ Z S) z := by
  have hs := orthogonalSplitting_prod_ofInnerProductSpace (Z := Z) σ
  exact (Fact.out : SplittingExtendsToCompletedLevel) _ _ _ _ _ _ j _ _ _ _ (hs.isOrderZeroWithAdjoint_left.adjoint_bounded j) (hs.isOrderZeroWithAdjoint_right.adjoint_bounded j) (hs.isOrderZeroWithAdjoint_left.bounded j)
    (hs.isOrderZeroWithAdjoint_right.bounded j) hs.incl_proj_add_incl_proj hs.proj_left_incl_left hs.proj_right_incl_right hs.proj_left_incl_right hs.proj_right_incl_left

end FiniteDimensionalScaleProduct
end MonopoleEquations
