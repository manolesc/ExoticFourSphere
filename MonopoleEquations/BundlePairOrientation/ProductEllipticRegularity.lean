import MonopoleEquations.BundlePairOrientation.ProductOperatorIndex
open scoped Topology
open Filter
noncomputable section
namespace MonopoleEquations
open InnerProductScale

namespace OrientationSignProduct
variable {S S₁ S' S₁' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S₁] [Module ℝ S₁]
  [AddCommGroup S'] [Module ℝ S'] [AddCommGroup S₁'] [Module ℝ S₁']

theorem hasEllipticRegularity_prodMap (hE : ContinuousExtensionProperties) (hX : SplittingExtendsToCompletedLevel) (hI : IndexCalculus) (σ : InnerProductScale S) (τ : InnerProductScale S₁)
    (σ' : InnerProductScale S') (τ' : InnerProductScale S₁') (P : S →ₗ[ℝ] S') (Q : S₁ →ₗ[ℝ] S₁')
    (hP : HasEllipticRegularity σ σ' 1 P) (hQ : HasEllipticRegularity τ τ' 1 Q) (hind : algebraicIndex (P.prodMap Q) = algebraicIndex P + algebraicIndex Q) :
    HasEllipticRegularity (σ.prod τ) (σ'.prod τ') 1 (P.prodMap Q) where
  isBoundedLinear k := isBoundedLinear_prod_of_eq_prodMap σ τ σ' τ' (k + 1) k _ P Q (fun u => rfl) (hP.isBoundedLinear k) (hQ.isBoundedLinear k)
  isFiniteIndex_and_index_eq k := by
    rw [continuousExtension_prod_eq_comp hE hX σ τ σ' τ' (k + 1) k _ P Q (fun u => rfl) (hP.isBoundedLinear k) (hQ.isBoundedLinear k)]
    have hM := (hI _ _ (σ.continuousExtension σ' (k + 1) k P)).2.2.2.2.2 _ _ (τ.continuousExtension τ' (k + 1) k Q)
      (hP.isFiniteIndex_and_index_eq k).1 (hQ.isFiniteIndex_and_index_eq k).1
    have h := isFiniteIndex_and_index_comp_equiv hI (completedLevelProdEquiv hE hX σ τ (k + 1)) (completedLevelProdEquiv hE hX σ' τ' k).symm _ hM.1
    refine ⟨h.1, ?_⟩
    rw [h.2, hM.2, (hP.isFiniteIndex_and_index_eq k).2, (hQ.isFiniteIndex_and_index_eq k).2, hind]
  exists_inclusion_eq_of_extension_eq_inclusion k x y hxy := by
    rw [continuousExtension_prod_eq_comp hE hX σ τ σ' τ' (k + 1) k _ P Q (fun u => rfl) (hP.isBoundedLinear k) (hQ.isBoundedLinear k),
      inclusion_prod_eq_comp hE hX σ' τ' (k + 1) k (Nat.le_succ k)] at hxy
    have h2 := congrArg (completedLevelProdEquiv hE hX σ' τ' k) hxy
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_prodMap'] at h2
    have h3 := congrArg Prod.fst h2
    have h4 := congrArg Prod.snd h2
    simp only [Prod.map_fst, Prod.map_snd] at h3 h4
    obtain ⟨z1, hz1⟩ := hP.exists_inclusion_eq_of_extension_eq_inclusion k _ _ h3
    obtain ⟨z2, hz2⟩ := hQ.exists_inclusion_eq_of_extension_eq_inclusion k _ _ h4
    refine ⟨(completedLevelProdEquiv hE hX σ τ (k + 1 + 1)).symm (z1, z2), ?_⟩
    rw [inclusion_prod_eq_comp hE hX σ τ (k + 1 + 1) (k + 1) (Nat.le_succ _)]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.coe_prodMap', Prod.map_apply,
      hz1, hz2, Prod.mk.eta, ContinuousLinearEquiv.symm_apply_apply]

theorem isEllipticOrderOne_prodMap_and_algebraicIndex (hE : ContinuousExtensionProperties) (hX : SplittingExtendsToCompletedLevel) (hI : IndexCalculus) (hH : HypoellipticConsequences) (σ : InnerProductScale S)
    (τ : InnerProductScale S₁) (σ' : InnerProductScale S') (τ' : InnerProductScale S₁') (P : S →ₗ[ℝ] S') (Q : S₁ →ₗ[ℝ] S₁')
    (hP : IsEllipticOrderOne σ σ' P) (hQ : IsEllipticOrderOne τ τ' Q) :
    IsEllipticOrderOne (σ.prod τ) (σ'.prod τ') (P.prodMap Q) ∧ algebraicIndex (P.prodMap Q) = algebraicIndex P + algebraicIndex Q := by
  obtain ⟨-, hk, hc, -⟩ := hH S σ S' σ' 1 P hP.isAdmissible_left hP.isAdmissible_right hP.hasEllipticRegularity
  obtain ⟨-, hk', hc', -⟩ := hH S₁ τ S₁' τ' 1 Q hQ.isAdmissible_left hQ.isAdmissible_right hQ.hasEllipticRegularity
  have hind : algebraicIndex (P.prodMap Q) = algebraicIndex P + algebraicIndex Q := algebraicIndex_prodMap P Q
  exact ⟨⟨isAdmissible_prod σ τ hP.isAdmissible_left hQ.isAdmissible_left, isAdmissible_prod σ' τ' hP.isAdmissible_right hQ.isAdmissible_right,
    hasEllipticRegularity_prodMap hE hX hI σ τ σ' τ' P Q hP.hasEllipticRegularity hQ.hasEllipticRegularity hind⟩, hind⟩

theorem preservesModOrderZero_prodMap (σ : InnerProductScale S) (τ : InnerProductScale S₁) (σ' : InnerProductScale S') (τ' : InnerProductScale S₁') (P : S →ₗ[ℝ] S')
    (Q : S₁ →ₗ[ℝ] S₁') (a : S ≃ₗ[ℝ] S) (b : S' ≃ₗ[ℝ] S') (a₁ : S₁ ≃ₗ[ℝ] S₁) (b₁ : S₁' ≃ₗ[ℝ] S₁')
    (h : PreservesModOrderZero σ σ' P a b) (h₁ : PreservesModOrderZero τ τ' Q a₁ b₁) :
    PreservesModOrderZero (σ.prod τ) (σ'.prod τ') (P.prodMap Q) (a.prodCongr a₁) (b.prodCongr b₁) where
  left_isOrderZeroEquiv := ⟨fun k => isBoundedLinear_prod_of_eq_prodMap σ τ σ τ k k _ a.toLinearMap a₁.toLinearMap (fun u => rfl) (h.left_isOrderZeroEquiv.1 k) (h₁.left_isOrderZeroEquiv.1 k),
    fun k => isBoundedLinear_prod_of_eq_prodMap σ τ σ τ k k _ a.symm.toLinearMap a₁.symm.toLinearMap (fun u => rfl)
      (h.left_isOrderZeroEquiv.2 k) (h₁.left_isOrderZeroEquiv.2 k)⟩
  right_isOrderZeroEquiv := ⟨fun k => isBoundedLinear_prod_of_eq_prodMap σ' τ' σ' τ' k k _ b.toLinearMap b₁.toLinearMap (fun u => rfl)
      (h.right_isOrderZeroEquiv.1 k) (h₁.right_isOrderZeroEquiv.1 k),
    fun k => isBoundedLinear_prod_of_eq_prodMap σ' τ' σ' τ' k k _ b.symm.toLinearMap b₁.symm.toLinearMap (fun u => rfl)
      (h.right_isOrderZeroEquiv.2 k) (h₁.right_isOrderZeroEquiv.2 k)⟩
  commutator_isOrderZero k := isBoundedLinear_prod_of_eq_prodMap σ τ σ' τ' k k _ (b.toLinearMap ∘ₗ P - P ∘ₗ a.toLinearMap)
    (b₁.toLinearMap ∘ₗ Q - Q ∘ₗ a₁.toLinearMap) (fun u => by simp) (h.commutator_isOrderZero k) (h₁.commutator_isOrderZero k)

end OrientationSignProduct
end MonopoleEquations
