import MonopoleEquations.WeightedAnalysis.ScaleProductAdmissible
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

theorem continuousExtension_prod_eq_snd_add_fst (hb : ∀ k, σ.IsBoundedLinear σ' (k + d) k (Q ∘ₗ LinearMap.inr ℝ Z S)) (k : ℕ)
    (e : ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ).CompletedLevel (k + d) ≃L[ℝ] ((InnerProductScale.ofInnerProductSpace Z).CompletedLevel (k + d) × σ.CompletedLevel (k + d)))
    (hes : ∀ y z, e.symm (y, z) = (InnerProductScale.ofInnerProductSpace Z).continuousExtension ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ) (k + d) (k + d)
      (LinearMap.inl ℝ Z S) y + σ.continuousExtension ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ) (k + d) (k + d) (LinearMap.inr ℝ Z S) z) :
    ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ).continuousExtension σ' (k + d) k Q =
      ((σ.continuousExtension σ' (k + d) k (Q ∘ₗ LinearMap.inr ℝ Z S)) ∘L ContinuousLinearMap.snd ℝ _ _ +
        ((InnerProductScale.ofInnerProductSpace Z).continuousExtension σ' (k + d) k (Q ∘ₗ LinearMap.inl ℝ Z S)) ∘L ContinuousLinearMap.fst ℝ _ _) ∘L
        (e : _ →L[ℝ] _) := by
  have hs := orthogonalSplitting_prod_ofInnerProductSpace (Z := Z) σ
  have hQ := isBoundedLinear_prod_of_isBoundedLinear_comp_inr σ σ' d Q hb k
  have hA := (continuousExtension_comp (InnerProductScale.ofInnerProductSpace Z) ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ) σ' (hs.isOrderZeroWithAdjoint_left.bounded (k + d)) hQ).2
  have hB := (continuousExtension_comp σ ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ) σ' (hs.isOrderZeroWithAdjoint_right.bounded (k + d)) hQ).2
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨y, z, rfl⟩ : ∃ y z, e.symm (y, z) = x := ⟨(e x).1, (e x).2, by simp⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, add_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [hes, map_add, hA, hB]
  simp only [ContinuousLinearMap.comp_apply]
  exact add_comm _ _

end FiniteDimensionalScaleProduct
end MonopoleEquations
