import MonopoleEquations.BundlePairOrientation.ProductLevelNorm
open scoped Topology
open Filter
noncomputable section
namespace MonopoleEquations
open InnerProductScale

namespace OrientationSignProduct
variable {S S₁ S' S₁' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S₁] [Module ℝ S₁]
  [AddCommGroup S'] [Module ℝ S'] [AddCommGroup S₁'] [Module ℝ S₁']

theorem levelNorm_zero (σ : InnerProductScale S) (k : ℕ) : σ.levelNorm k 0 = 0 := by simp [InnerProductScale.levelNorm]

theorem isBoundedLinear_prod_of_eq_prodMap (σ : InnerProductScale S) (τ : InnerProductScale S₁) (σ' : InnerProductScale S') (τ' : InnerProductScale S₁') (j k : ℕ)
    (F : S × S₁ →ₗ[ℝ] S' × S₁') (P : S →ₗ[ℝ] S') (Q : S₁ →ₗ[ℝ] S₁')
    (hF : ∀ u, F u = (P u.1, Q u.2)) (hP : σ.IsBoundedLinear σ' j k P) (hQ : τ.IsBoundedLinear τ' j k Q) :
    (σ.prod τ).IsBoundedLinear (σ'.prod τ') j k F := by
  obtain ⟨C1, h1⟩ := hP
  obtain ⟨C2, h2⟩ := hQ
  refine ⟨|C1| + |C2|, fun u => ?_⟩
  have a := levelNorm_prod_le_add σ' τ' k (P u.1, Q u.2)
  rw [hF]
  have b1 := h1 u.1
  have b2 := h2 u.2
  have c1 := levelNorm_fst_le σ τ j u
  have c2 := levelNorm_snd_le σ τ j u
  have d1 : C1 * σ.levelNorm j u.1 ≤ |C1| * (σ.prod τ).levelNorm j u :=
    (mul_le_mul_of_nonneg_right (le_abs_self C1) (levelNorm_nonneg _ _ _)).trans
      (mul_le_mul_of_nonneg_left c1 (abs_nonneg _))
  have d2 : C2 * τ.levelNorm j u.2 ≤ |C2| * (σ.prod τ).levelNorm j u :=
    (mul_le_mul_of_nonneg_right (le_abs_self C2) (levelNorm_nonneg _ _ _)).trans
      (mul_le_mul_of_nonneg_left c2 (abs_nonneg _))
  linarith

theorem isBoundedLinear_fst (σ : InnerProductScale S) (τ : InnerProductScale S₁) (k : ℕ) :
    (σ.prod τ).IsBoundedLinear σ k k (LinearMap.fst ℝ S S₁) :=
  ⟨1, fun u => by simpa using levelNorm_fst_le σ τ k u⟩

theorem isBoundedLinear_snd (σ : InnerProductScale S) (τ : InnerProductScale S₁) (k : ℕ) :
    (σ.prod τ).IsBoundedLinear τ k k (LinearMap.snd ℝ S S₁) :=
  ⟨1, fun u => by simpa using levelNorm_snd_le σ τ k u⟩

theorem isBoundedLinear_inl (σ : InnerProductScale S) (τ : InnerProductScale S₁) (k : ℕ) :
    σ.IsBoundedLinear (σ.prod τ) k k (LinearMap.inl ℝ S S₁) :=
  ⟨1, fun u => by simpa [levelNorm_zero] using levelNorm_prod_le_add σ τ k (u, 0)⟩

theorem isBoundedLinear_inr (σ : InnerProductScale S) (τ : InnerProductScale S₁) (k : ℕ) :
    τ.IsBoundedLinear (σ.prod τ) k k (LinearMap.inr ℝ S S₁) :=
  ⟨1, fun u => by simpa [levelNorm_zero] using levelNorm_prod_le_add σ τ k (0, u)⟩

theorem exists_continuousLinearEquiv_completedLevel_prod (hE : ContinuousExtensionProperties) (hX : SplittingExtendsToCompletedLevel) (σ : InnerProductScale S) (τ : InnerProductScale S₁) (k : ℕ) :
    ∃ e : (σ.prod τ).CompletedLevel k ≃L[ℝ] σ.CompletedLevel k × τ.CompletedLevel k, ∀ u, e ((σ.prod τ).toCompletedLevel k u) = (σ.toCompletedLevel k u.1, τ.toCompletedLevel k u.2) := by
  obtain ⟨e, he, -⟩ := hX (S × S₁) (σ.prod τ) S σ S₁ τ k (LinearMap.fst ℝ S S₁) (LinearMap.snd ℝ S S₁)
    (LinearMap.inl ℝ S S₁) (LinearMap.inr ℝ S S₁) (isBoundedLinear_fst σ τ k) (isBoundedLinear_snd σ τ k) (isBoundedLinear_inl σ τ k)
    (isBoundedLinear_inr σ τ k) (fun u => by simp) (fun u => by simp) (fun u => by simp) (fun u => by simp)
    (fun u => by simp)
  obtain ⟨-, -, -, -, -, -, -, hext1, -⟩ := hE (S × S₁) (σ.prod τ) S σ k k
  obtain ⟨-, -, -, -, -, -, -, hext2, -⟩ := hE (S × S₁) (σ.prod τ) S₁ τ k k
  refine ⟨e, fun u => ?_⟩
  rw [he, hext1 _ (isBoundedLinear_fst σ τ k), hext2 _ (isBoundedLinear_snd σ τ k)]
  rfl

def completedLevelProdEquiv (hE : ContinuousExtensionProperties) (hX : SplittingExtendsToCompletedLevel) (σ : InnerProductScale S) (τ : InnerProductScale S₁) (k : ℕ) :
    (σ.prod τ).CompletedLevel k ≃L[ℝ] σ.CompletedLevel k × τ.CompletedLevel k :=
  Classical.choose (exists_continuousLinearEquiv_completedLevel_prod hE hX σ τ k)

theorem completedLevelProdEquiv_toCompletedLevel (hE : ContinuousExtensionProperties) (hX : SplittingExtendsToCompletedLevel) (σ : InnerProductScale S) (τ : InnerProductScale S₁) (k : ℕ) (u : S × S₁) :
    completedLevelProdEquiv hE hX σ τ k ((σ.prod τ).toCompletedLevel k u) = (σ.toCompletedLevel k u.1, τ.toCompletedLevel k u.2) :=
  Classical.choose_spec (exists_continuousLinearEquiv_completedLevel_prod hE hX σ τ k) u

theorem completedLevelProdEquiv_symm_toCompletedLevel (hE : ContinuousExtensionProperties) (hX : SplittingExtendsToCompletedLevel) (σ : InnerProductScale S) (τ : InnerProductScale S₁) (k : ℕ)
    (u : S) (v : S₁) : (completedLevelProdEquiv hE hX σ τ k).symm (σ.toCompletedLevel k u, τ.toCompletedLevel k v) = (σ.prod τ).toCompletedLevel k (u, v) := by
  rw [ContinuousLinearEquiv.symm_apply_eq, completedLevelProdEquiv_toCompletedLevel]

theorem continuousExtension_prod_eq_comp (hE : ContinuousExtensionProperties) (hX : SplittingExtendsToCompletedLevel) (σ : InnerProductScale S) (τ : InnerProductScale S₁) (σ' : InnerProductScale S')
    (τ' : InnerProductScale S₁') (j k : ℕ) (F : S × S₁ →ₗ[ℝ] S' × S₁') (P : S →ₗ[ℝ] S') (Q : S₁ →ₗ[ℝ] S₁')
    (hF : ∀ u, F u = (P u.1, Q u.2)) (hP : σ.IsBoundedLinear σ' j k P) (hQ : τ.IsBoundedLinear τ' j k Q) :
    (σ.prod τ).continuousExtension (σ'.prod τ') j k F =
      ((completedLevelProdEquiv hE hX σ' τ' k).symm : σ'.CompletedLevel k × τ'.CompletedLevel k →L[ℝ] (σ'.prod τ').CompletedLevel k) ∘L
        ((σ.continuousExtension σ' j k P).prodMap (τ.continuousExtension τ' j k Q)) ∘L
        (completedLevelProdEquiv hE hX σ τ j : (σ.prod τ).CompletedLevel j →L[ℝ] σ.CompletedLevel j × τ.CompletedLevel j) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, huniq, -⟩ := hE (S × S₁) (σ.prod τ) (S' × S₁') (σ'.prod τ') j k
  obtain ⟨-, -, -, -, -, -, -, hP', -⟩ := hE S σ S' σ' j k
  obtain ⟨-, -, -, -, -, -, -, hQ', -⟩ := hE S₁ τ S₁' τ' j k
  refine (huniq F _ (fun u => ?_)).2
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe, Function.comp_apply,
    completedLevelProdEquiv_toCompletedLevel, hF]
  rw [ContinuousLinearMap.coe_prodMap', Prod.map_apply, hP' P hP, hQ' Q hQ, completedLevelProdEquiv_symm_toCompletedLevel]

end OrientationSignProduct
end MonopoleEquations
