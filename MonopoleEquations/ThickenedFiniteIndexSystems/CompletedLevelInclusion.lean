import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace EllipticRegularityFiniteKernel
open InnerProductScale

variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

section
variable [hE : Fact ContinuousExtensionProperties] (σ : InnerProductScale S)

theorem norm_toCompletedLevel (k : ℕ) (u : S) : ‖σ.toCompletedLevel k u‖ = σ.levelNorm k u :=
  (hE.out S σ S σ k k).1 u
theorem inner_toCompletedLevel (k : ℕ) (u v : S) : ⟪σ.toCompletedLevel k u, σ.toCompletedLevel k v⟫ = σ.innerForm k u v :=
  (hE.out S σ S σ k k).2.1 u v
theorem denseRange_toCompletedLevel (k : ℕ) : DenseRange (σ.toCompletedLevel k) := (hE.out S σ S σ k k).2.2.1
theorem toCompletedLevel_injective (k : ℕ) : Function.Injective (σ.toCompletedLevel k) := (hE.out S σ S σ k k).2.2.2.1
theorem inclusion_toCompletedLevel {j k : ℕ} (h : k ≤ j) (u : S) : σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u :=
  ((hE.out S σ S σ j k).2.2.2.2.2.1 h).1 u
theorem inclusion_self (k : ℕ) : σ.inclusion k k = 1 := (hE.out S σ S σ k k).2.2.2.2.2.2.1
theorem inclusion_self_apply (k : ℕ) (x : σ.CompletedLevel k) : σ.inclusion k k x = x := by
  rw [inclusion_self]; rfl
theorem continuousExtension_toCompletedLevel (σ' : InnerProductScale S') {j k : ℕ} {P : S →ₗ[ℝ] S'} (h : σ.IsBoundedLinear σ' j k P) (u : S) :
    σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  (hE.out S σ S' σ' j k).2.2.2.2.2.2.2.1 P h u

theorem continuousLinearMap_ext_toCompletedLevel {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    (T T' : σ.CompletedLevel j →L[ℝ] E) (h : ∀ u, T (σ.toCompletedLevel j u) = T' (σ.toCompletedLevel j u)) : T = T' :=
  ContinuousLinearMap.ext fun x =>
    congrFun ((denseRange_toCompletedLevel σ j).equalizer T.continuous T'.continuous (funext h)) x

theorem inclusion_inclusion {k j m : ℕ} (hkj : k ≤ j) (hjm : j ≤ m) (x : σ.CompletedLevel m) :
    σ.inclusion j k (σ.inclusion m j x) = σ.inclusion m k x := by
  have : σ.inclusion j k ∘L σ.inclusion m j = σ.inclusion m k := continuousLinearMap_ext_toCompletedLevel σ _ _ fun u => by
    simp only [ContinuousLinearMap.comp_apply]
    rw [inclusion_toCompletedLevel σ hjm, inclusion_toCompletedLevel σ hkj, inclusion_toCompletedLevel σ (hkj.trans hjm)]
  exact congrArg (fun T => T x) this

theorem inclusion_continuousExtension (σ' : InnerProductScale S') {P : S →ₗ[ℝ] S'} {j₁ j₂ k₁ k₂ : ℕ} (hj : j₂ ≤ j₁) (hk : k₂ ≤ k₁)
    (h₁ : σ.IsBoundedLinear σ' j₁ k₁ P) (h₂ : σ.IsBoundedLinear σ' j₂ k₂ P) (x : σ.CompletedLevel j₁) :
    σ'.inclusion k₁ k₂ (σ.continuousExtension σ' j₁ k₁ P x) = σ.continuousExtension σ' j₂ k₂ P (σ.inclusion j₁ j₂ x) := by
  have : σ'.inclusion k₁ k₂ ∘L σ.continuousExtension σ' j₁ k₁ P = σ.continuousExtension σ' j₂ k₂ P ∘L σ.inclusion j₁ j₂ :=
    continuousLinearMap_ext_toCompletedLevel σ _ _ fun u => by
      simp only [ContinuousLinearMap.comp_apply]
      rw [continuousExtension_toCompletedLevel σ σ' h₁, inclusion_toCompletedLevel σ' hk, inclusion_toCompletedLevel σ hj, continuousExtension_toCompletedLevel σ σ' h₂]
  exact congrArg (fun T => T x) this

theorem eq_zero_of_inner_toCompletedLevel_eq_zero {k : ℕ} (z : σ.CompletedLevel k) (h : ∀ v, ⟪z, σ.toCompletedLevel k v⟫ = 0) : z = 0 := by
  have : ∀ y, ⟪z, y⟫ = 0 := fun y =>
    (denseRange_toCompletedLevel σ k).induction_on y (isClosed_eq (continuous_const.inner continuous_id)
      continuous_const) h
  exact inner_self_eq_zero.1 (this z)

theorem inner_continuousExtension_eq_inner_adjoint (σ' : InnerProductScale S') {P : S →ₗ[ℝ] S'} {Ps : S' →ₗ[ℝ] S} (hP : HasEllipticEstimate σ σ' P Ps)
    (k : ℕ) (x : σ.CompletedLevel (k + 1)) (v : S') :
    ⟪σ'.inclusion k 0 (σ.continuousExtension σ' (k + 1) k P x), σ'.toCompletedLevel 0 v⟫ = ⟪σ.inclusion (k + 1) 0 x, σ.toCompletedLevel 0 (Ps v)⟫ := by
  refine (denseRange_toCompletedLevel σ (k + 1)).induction_on x
    (isClosed_eq (Continuous.inner (by fun_prop) continuous_const)
      (Continuous.inner (by fun_prop) continuous_const)) fun u => ?_
  rw [continuousExtension_toCompletedLevel σ σ' (hP.bounded_succ k), inclusion_toCompletedLevel σ' (Nat.zero_le k), inclusion_toCompletedLevel σ (Nat.zero_le _), inner_toCompletedLevel, inner_toCompletedLevel,
    hP.inner_apply_eq_inner_adjoint]

end

section
variable [hI : Fact InclusionProperties] (σ : InnerProductScale S)
theorem inclusion_injective (hσ : σ.HasInjectiveInclusion) {j k : ℕ} (h : k ≤ j) : Function.Injective (σ.inclusion j k) :=
  (hI.out S σ).1 hσ j k h
theorem isFiniteRankLimit_inclusion (hσ : σ.HasCompactEmbedding) {j k : ℕ} (h : k < j) : IsFiniteRankLimit (σ.inclusion j k) :=
  (hI.out S σ).2.1 hσ j k h
theorem exists_toCompletedLevel_eq_of_forall_lift (hσ : σ.IsAdmissible) (k : ℕ) (x : σ.CompletedLevel k)
    (h : ∀ m, k ≤ m → ∃ y : σ.CompletedLevel m, σ.inclusion m k y = x) : ∃ s, σ.toCompletedLevel k s = x :=
  (hI.out S σ).2.2.1 hσ.hasInjectiveInclusion hσ.isCompleteAllLevels k x h
end

end EllipticRegularityFiniteKernel
end MonopoleEquations
