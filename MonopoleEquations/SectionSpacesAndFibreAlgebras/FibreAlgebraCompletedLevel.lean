import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace FibreAlgebraGaugeEmbedding
open InnerProductScale

variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem eq_of_comp_toCompletedLevel_eq (hE : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} (P : S →ₗ[ℝ] S')
    (T₁ T₂ : σ.CompletedLevel j →L[ℝ] σ'.CompletedLevel k) (h₁ : ∀ u, T₁ (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u))
    (h₂ : ∀ u, T₂ (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u)) : T₁ = T₂ := by
  have e := (hE S σ S' σ' j k).2.2.2.2.2.2.2.2.2.1
  rw [← (e P T₁ h₁).2, ← (e P T₂ h₂).2]

theorem continuousExtension_toCompletedLevel (hE : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (hb : σ.IsBoundedLinear σ' j k P) (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  (hE S σ S' σ' j k).2.2.2.2.2.2.2.1 P hb u

theorem inclusion_toCompletedLevel (hE : ContinuousExtensionProperties) {σ : InnerProductScale S} {j k : ℕ} (hk : k ≤ j) (u : S) :
    σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u :=
  ((hE S σ S σ j k).2.2.2.2.2.1 hk).1 u

theorem exists_preimage_inclusion_of_equiv (hE : ContinuousExtensionProperties) {σ τ : InnerProductScale S} {σ' τ' : InnerProductScale S'} (P : S →ₗ[ℝ] S')
    (he : σ.IsEquivalent τ) (he' : σ'.IsEquivalent τ') (hb : ∀ k, σ.IsBoundedLinear σ' (k + 1) k P)
    (hb' : ∀ k, τ.IsBoundedLinear τ' (k + 1) k P)
    (hreg : ∀ k (x : τ.CompletedLevel (k + 1)) (y : τ'.CompletedLevel (k + 1)), τ.continuousExtension τ' (k + 1) k P x = τ'.inclusion (k + 1) k y →
      ∃ z : τ.CompletedLevel (k + 2), τ.inclusion (k + 2) (k + 1) z = x) :
    ∀ k (x : σ.CompletedLevel (k + 1)) (y : σ'.CompletedLevel (k + 1)), σ.continuousExtension σ' (k + 1) k P x = σ'.inclusion (k + 1) k y →
      ∃ z : σ.CompletedLevel (k + 2), σ.inclusion (k + 2) (k + 1) z = x := by
  intro k x y hxy
  let I : ∀ m, σ.CompletedLevel m →L[ℝ] τ.CompletedLevel m := fun m => σ.continuousExtension τ m m LinearMap.id
  let I' : ∀ m, σ'.CompletedLevel m →L[ℝ] τ'.CompletedLevel m := fun m => σ'.continuousExtension τ' m m LinearMap.id
  let J : ∀ m, τ.CompletedLevel m →L[ℝ] σ.CompletedLevel m := fun m => τ.continuousExtension σ m m LinearMap.id
  have hI : ∀ m u, I m (σ.toCompletedLevel m u) = τ.toCompletedLevel m u := fun m u => continuousExtension_toCompletedLevel hE (he m).1 u
  have hI' : ∀ m u, I' m (σ'.toCompletedLevel m u) = τ'.toCompletedLevel m u := fun m u => continuousExtension_toCompletedLevel hE (he' m).1 u
  have hJ : ∀ m u, J m (τ.toCompletedLevel m u) = σ.toCompletedLevel m u := fun m u => continuousExtension_toCompletedLevel hE (he m).2 u
  have c1 : τ.continuousExtension τ' (k + 1) k P ∘L I (k + 1) = I' k ∘L σ.continuousExtension σ' (k + 1) k P :=
    eq_of_comp_toCompletedLevel_eq hE P _ _ (fun u => by simp [hI, continuousExtension_toCompletedLevel hE (hb' k)])
      (fun u => by simp [continuousExtension_toCompletedLevel hE (hb k), hI'])
  have c2 : τ'.inclusion (k + 1) k ∘L I' (k + 1) = I' k ∘L σ'.inclusion (k + 1) k :=
    eq_of_comp_toCompletedLevel_eq hE LinearMap.id _ _ (fun u => by simp [hI', inclusion_toCompletedLevel hE (Nat.le_succ k)])
      (fun u => by simp [inclusion_toCompletedLevel hE (Nat.le_succ k), hI'])
  have c3 : σ.inclusion (k + 2) (k + 1) ∘L J (k + 2) = J (k + 1) ∘L τ.inclusion (k + 2) (k + 1) :=
    eq_of_comp_toCompletedLevel_eq hE LinearMap.id _ _ (fun u => by simp [hJ, inclusion_toCompletedLevel hE (Nat.le_succ (k + 1))])
      (fun u => by simp [inclusion_toCompletedLevel hE (Nat.le_succ (k + 1)), hJ])
  have c4 : J (k + 1) ∘L I (k + 1) = ContinuousLinearMap.id ℝ _ :=
    eq_of_comp_toCompletedLevel_eq hE LinearMap.id _ _ (fun u => by simp [hI, hJ]) (fun u => by simp)
  obtain ⟨z, hz⟩ := hreg k (I (k + 1) x) (I' (k + 1) y) (by
    have h1 := congrArg (fun T => T x) c1
    have h2 := congrArg (fun T => T y) c2
    simp only [ContinuousLinearMap.comp_apply] at h1 h2
    rw [h1, h2, hxy])
  refine ⟨J (k + 2) z, ?_⟩
  have h3 := congrArg (fun T => T z) c3
  have h4 := congrArg (fun T => T x) c4
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h3 h4
  rw [h3, hz, h4]

end FibreAlgebraGaugeEmbedding
end MonopoleEquations
