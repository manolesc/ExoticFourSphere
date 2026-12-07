import MonopoleEquations.ThickenedFiniteIndexSystems.AdjointCompositionKernel
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace AdjointCompositionRegularity
open InnerProductScale

variable {S S' L : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup L] [Module ℝ L]

theorem hasEllipticRegularity_comp_adjoint (hE : ContinuousExtensionProperties) (hI : IndexCalculus) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {T : S →ₗ[ℝ] S'}
    {Ts : S' →ₗ[ℝ] S} (hT : HasEllipticRegularity σ σ' 1 T) (hTs : HasEllipticRegularity σ' σ 1 Ts)
    (hind : algebraicIndex (T ∘ₗ Ts) = algebraicIndex T + algebraicIndex Ts) : HasEllipticRegularity σ' σ' 2 (T ∘ₗ Ts) where
  isBoundedLinear k := isBoundedLinear_comp hE (hTs.isBoundedLinear (k + 1)) (hT.isBoundedLinear k)
  isFiniteIndex_and_index_eq k := by
    have e : σ'.continuousExtension σ' (k + 2) k (T ∘ₗ Ts) =
        σ.continuousExtension σ' (k + 1) k T ∘L σ'.continuousExtension σ (k + 1 + 1) (k + 1) Ts :=
      continuousExtension_comp hE (hTs.isBoundedLinear (k + 1)) (hT.isBoundedLinear k)
    rw [e]
    obtain ⟨f1, i1⟩ := hT.isFiniteIndex_and_index_eq k
    obtain ⟨f2, i2⟩ := hTs.isFiniteIndex_and_index_eq (k + 1)
    obtain ⟨f, i⟩ := (hI (σ'.CompletedLevel (k + 1 + 1)) (σ.CompletedLevel (k + 1)) (σ'.continuousExtension σ (k + 1 + 1) (k + 1) Ts)).2.2.2.2.1
      (σ'.CompletedLevel k) (σ.continuousExtension σ' (k + 1) k T) f2 f1
    exact ⟨f, by rw [i, i1, i2, hind]⟩
  exists_inclusion_eq_of_extension_eq_inclusion k x y h := by
    have e : σ'.continuousExtension σ' (k + 2) k (T ∘ₗ Ts) =
        σ.continuousExtension σ' (k + 1) k T ∘L σ'.continuousExtension σ (k + 1 + 1) (k + 1) Ts :=
      continuousExtension_comp hE (hTs.isBoundedLinear (k + 1)) (hT.isBoundedLinear k)
    rw [e, ContinuousLinearMap.comp_apply] at h
    obtain ⟨z1, hz1⟩ := hT.exists_inclusion_eq_of_extension_eq_inclusion k _ y h
    obtain ⟨z, hz⟩ := hTs.exists_inclusion_eq_of_extension_eq_inclusion (k + 1) x z1 hz1.symm
    exact ⟨z, hz⟩

def offDiagonalCorrection (T : S →ₗ[ℝ] S') (Ts : S' →ₗ[ℝ] S) (i : L →ₗ[ℝ] S') (p : S' →ₗ[ℝ] L) : S' →ₗ[ℝ] S' :=
  (LinearMap.id + (-1 : ℝ) • ((T ∘ₗ Ts ∘ₗ i - i ∘ₗ p ∘ₗ T ∘ₗ Ts ∘ₗ i) ∘ₗ p)) +
    (-1 : ℝ) • (i ∘ₗ (p ∘ₗ T ∘ₗ Ts - p ∘ₗ T ∘ₗ Ts ∘ₗ i ∘ₗ p))

variable (T : S →ₗ[ℝ] S') (Ts : S' →ₗ[ℝ] S) (i : L →ₗ[ℝ] S') (p : S' →ₗ[ℝ] L)

theorem add_offDiagonalCorrection_comp_eq_comp (hpi : ∀ ξ, p (i ξ) = ξ) :
    (T ∘ₗ Ts + offDiagonalCorrection T Ts i p) ∘ₗ i = i ∘ₗ (p ∘ₗ T ∘ₗ Ts ∘ₗ i + LinearMap.id) := by
  ext ξ
  simp [offDiagonalCorrection, hpi]
  abel

theorem comp_add_offDiagonalCorrection_eq_comp (hpi : ∀ ξ, p (i ξ) = ξ) :
    p ∘ₗ (T ∘ₗ Ts + offDiagonalCorrection T Ts i p) = (p ∘ₗ T ∘ₗ Ts ∘ₗ i + LinearMap.id) ∘ₗ p := by
  ext v
  simp [offDiagonalCorrection, hpi]
  abel

theorem offDiagonalCorrection_isBoundedLinear (hE : ContinuousExtensionProperties) {σ' : InnerProductScale S'} {lam : InnerProductScale L} (hO : IsOrderZeroWithAdjoint lam σ' i p)
    (h1 : ∀ k, lam.IsBoundedLinear σ' (k + 1) k (T ∘ₗ Ts ∘ₗ i - i ∘ₗ p ∘ₗ T ∘ₗ Ts ∘ₗ i))
    (h2 : ∀ k, σ'.IsBoundedLinear lam (k + 1) k (p ∘ₗ T ∘ₗ Ts - p ∘ₗ T ∘ₗ Ts ∘ₗ i ∘ₗ p)) (k : ℕ) :
    σ'.IsBoundedLinear σ' (k + 1) k (offDiagonalCorrection T Ts i p) :=
  isBoundedLinear_add_smul hE (-1) (isBoundedLinear_add_smul hE (-1) (isBoundedLinear_id_of_le hE (Nat.le_succ k))
    (isBoundedLinear_comp hE (hO.adjoint_bounded (k + 1)) (h1 k))) (isBoundedLinear_comp hE (h2 k) (hO.bounded k))

theorem inner_le_inner_add_offDiagonalCorrection {σ : InnerProductScale S} {σ' : InnerProductScale S'} {lam : InnerProductScale L}
    (adjT : ∀ u v, σ'.innerForm 0 (T u) v = σ.innerForm 0 u (Ts v)) (hO : IsOrderZeroWithAdjoint lam σ' i p) (v : S') :
    σ'.innerForm 0 v v ≤ σ'.innerForm 0 ((T ∘ₗ Ts + offDiagonalCorrection T Ts i p) v) v := by
  have hπ : ∀ x, σ'.innerForm 0 (i (p x)) v = σ'.innerForm 0 x (i (p v)) := fun x => by
    rw [hO.inner_apply_eq_inner_adjoint, σ'.inner_symm 0 x, hO.inner_apply_eq_inner_adjoint]; exact lam.inner_symm _ _ _
  have a1 := inner_comp_adjoint_self_nonneg adjT (v - i (p v))
  have a2 := inner_comp_adjoint_self_nonneg adjT (i (p v))
  have e1 := hπ (T (Ts v))
  have e2 := hπ (T (Ts (i (p v))))
  simp only [offDiagonalCorrection, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.id_apply, map_add, map_sub, map_smul, smul_eq_mul] at a1 ⊢
  linarith

theorem injective_add_offDiagonalCorrection {σ : InnerProductScale S} {σ' : InnerProductScale S'} {lam : InnerProductScale L}
    (adjT : ∀ u v, σ'.innerForm 0 (T u) v = σ.innerForm 0 u (Ts v)) (hO : IsOrderZeroWithAdjoint lam σ' i p) :
    Function.Injective (T ∘ₗ Ts + offDiagonalCorrection T Ts i p) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have h := inner_le_inner_add_offDiagonalCorrection T Ts i p adjT hO v
  rw [hv] at h
  simp only [map_zero, LinearMap.zero_apply] at h
  exact σ'.eq_zero_of_inner_self_eq_zero v (le_antisymm h (σ'.inner_zero_self_nonneg v))

end AdjointCompositionRegularity
end MonopoleEquations
