import MonopoleEquations.WeightedAnalysis.ContinuousExtensionProd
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

theorem exists_inclusion_eq_of_continuousExtension_prod_eq (hb : ∀ k, σ.IsBoundedLinear σ' (k + d) k (Q ∘ₗ LinearMap.inr ℝ Z S))
    (hr : ∀ k (x : σ.CompletedLevel (k + d)) (y : σ'.CompletedLevel (k + 1)),
      σ.continuousExtension σ' (k + d) k (Q ∘ₗ LinearMap.inr ℝ Z S) x = σ'.inclusion (k + 1) k y →
      ∃ z : σ.CompletedLevel (k + 1 + d), σ.inclusion (k + 1 + d) (k + d) z = x)
    (k : ℕ) (x : ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ).CompletedLevel (k + d)) (y : σ'.CompletedLevel (k + 1))
    (hxy : ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ).continuousExtension σ' (k + d) k Q x = σ'.inclusion (k + 1) k y) :
    ∃ z : ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ).CompletedLevel (k + 1 + d),
      ((InnerProductScale.ofInnerProductSpace Z).orthogonalProd σ).inclusion (k + 1 + d) (k + d) z = x := by
  obtain ⟨e, -, hes⟩ := exists_completedLevel_prod_equiv (Z := Z) σ (k + d)
  obtain ⟨e', -, hes'⟩ := exists_completedLevel_prod_equiv (Z := Z) σ (k + 1 + d)
  have hs := orthogonalSplitting_prod_ofInnerProductSpace (Z := Z) σ
  have hN : (InnerProductScale.ofInnerProductSpace Z).IsBoundedLinear σ' (k + d) k (Q ∘ₗ LinearMap.inl ℝ Z S) :=
    (((Fact.out : InnerProductSpaceScaleLaws) Z).2.2 S' σ').1 _ _ _
  obtain ⟨y0, z0, rfl⟩ : ∃ y z, e.symm (y, z) = x := ⟨(e x).1, (e x).2, by simp⟩
  obtain ⟨u, rfl⟩ := surjective_toCompletedLevel_ofInnerProductSpace (k + d) y0
  have hT := congrArg (fun T => T (e.symm ((InnerProductScale.ofInnerProductSpace Z).toCompletedLevel (k + d) u, z0)))
    (continuousExtension_prod_eq_snd_add_fst σ σ' d Q hb k e hes)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, add_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd'] at hT
  rw [continuousExtension_toCompletedLevel (InnerProductScale.ofInnerProductSpace Z) σ' hN u] at hT
  obtain ⟨w, hw⟩ := hr k z0 (y - σ'.toCompletedLevel (k + 1) ((Q ∘ₗ LinearMap.inl ℝ Z S) u)) (by
    rw [map_sub, inclusion_toCompletedLevel σ' (Nat.le_succ k), ← hxy, hT]
    exact (add_sub_cancel_right _ _).symm)
  refine ⟨e'.symm ((InnerProductScale.ofInnerProductSpace Z).toCompletedLevel (k + 1 + d) u, w), ?_⟩
  rw [hes', hes, map_add, inclusion_comp_continuousExtension (InnerProductScale.ofInnerProductSpace Z) _ _ hs.isOrderZeroWithAdjoint_left.bounded (by omega),
    inclusion_comp_continuousExtension σ _ _ hs.isOrderZeroWithAdjoint_right.bounded (by omega), inclusion_toCompletedLevel (InnerProductScale.ofInnerProductSpace Z) (by omega), hw]

end FiniteDimensionalScaleProduct
end MonopoleEquations
