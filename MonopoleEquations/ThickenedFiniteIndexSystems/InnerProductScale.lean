import MonopoleEquations.ThickenedFiniteIndexSystems.FiniteIndexRelativeSign
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations

structure InnerProductScale (S : Type) [AddCommGroup S] [Module ℝ S] where
  innerForm : ℕ → S →ₗ[ℝ] S →ₗ[ℝ] ℝ
  inner_symm : ∀ k u v, innerForm k u v = innerForm k v u
  inner_zero_self_nonneg : ∀ u, 0 ≤ innerForm 0 u u
  eq_zero_of_inner_self_eq_zero : ∀ u, innerForm 0 u u = 0 → u = 0
  inner_self_le_succ : ∀ k u, innerForm k u u ≤ innerForm (k + 1) u u

namespace InnerProductScale
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']
theorem inner_zero_le (σ : InnerProductScale S) (k : ℕ) (u : S) : σ.innerForm 0 u u ≤ σ.innerForm k u u := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact ih.trans (σ.inner_self_le_succ k u)
def levelNorm (σ : InnerProductScale S) (k : ℕ) (u : S) : ℝ := √(σ.innerForm k u u)
def Level (_σ : InnerProductScale S) (_k : ℕ) : Type := S
instance instAddCommGroupLevel (σ : InnerProductScale S) (k : ℕ) : AddCommGroup (σ.Level k) :=
  inferInstanceAs (AddCommGroup S)
instance instModuleRealLevel (σ : InnerProductScale S) (k : ℕ) : Module ℝ (σ.Level k) :=
  inferInstanceAs (Module ℝ S)
@[reducible] def levelInnerProductData (σ : InnerProductScale S) (k : ℕ) : InnerProductSpace.Core ℝ (σ.Level k) where
  inner u v := σ.innerForm k u v
  conj_inner_symm u v := by simpa using σ.inner_symm k v u
  re_inner_nonneg u := by simpa using (σ.inner_zero_self_nonneg u).trans (σ.inner_zero_le k u)
  add_left u v w := LinearMap.map_add₂ (σ.innerForm k) u v w
  smul_left u v r := LinearMap.map_smul₂ (σ.innerForm k) r u v
  definite u h := σ.eq_zero_of_inner_self_eq_zero u (le_antisymm ((σ.inner_zero_le k u).trans (le_of_eq h)) (σ.inner_zero_self_nonneg u))
instance instNormedAddCommGroupLevel (σ : InnerProductScale S) (k : ℕ) : NormedAddCommGroup (σ.Level k) :=
  (σ.levelInnerProductData k).toNormedAddCommGroup
instance instInnerProductSpaceRealLevel (σ : InnerProductScale S) (k : ℕ) : InnerProductSpace ℝ (σ.Level k) :=
  .ofCore (σ.levelInnerProductData k).toCore
abbrev CompletedLevel (σ : InnerProductScale S) (k : ℕ) : Type := UniformSpace.Completion (σ.Level k)
def toCompletedLevel (σ : InnerProductScale S) (k : ℕ) : S →ₗ[ℝ] σ.CompletedLevel k :=
  (UniformSpace.Completion.toComplL (𝕜 := ℝ) (E := σ.Level k)).toLinearMap
def IsFundamentalSeq (σ : InnerProductScale S) (k : ℕ) (u : ℕ → S) : Prop :=
  ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, σ.levelNorm k (u m - u n) < ε
def HasCompactEmbedding (σ : InnerProductScale S) : Prop := ∀ (k : ℕ) (u : ℕ → S) (C : ℝ), (∀ n, σ.levelNorm (k + 1) (u n) ≤ C) →
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ σ.IsFundamentalSeq k (u ∘ φ)
def HasInjectiveInclusion (σ : InnerProductScale S) : Prop := ∀ (k : ℕ) (u : ℕ → S), σ.IsFundamentalSeq (k + 1) u →
  Tendsto (fun n => σ.levelNorm k (u n)) atTop (𝓝 0) → Tendsto (fun n => σ.levelNorm (k + 1) (u n)) atTop (𝓝 0)
def IsCompleteAllLevels (σ : InnerProductScale S) : Prop := ∀ u : ℕ → S, (∀ k, σ.IsFundamentalSeq k u) →
  ∃ s, ∀ k, Tendsto (fun n => σ.levelNorm k (u n - s)) atTop (𝓝 0)
structure IsAdmissible (σ : InnerProductScale S) : Prop where
  hasCompactEmbedding : σ.HasCompactEmbedding
  hasInjectiveInclusion : σ.HasInjectiveInclusion
  isCompleteAllLevels : σ.IsCompleteAllLevels
def IsBoundedLinear (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (P : S →ₗ[ℝ] S') : Prop :=
  ∃ C, ∀ u, σ'.levelNorm k (P u) ≤ C * σ.levelNorm j u
def IsBoundedBilinear (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (i j k : ℕ) (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') : Prop :=
  ∃ C, ∀ u v, σ''.levelNorm k (Q u v) ≤ C * σ.levelNorm i u * σ'.levelNorm j v
open Classical in
def continuousExtension (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (P : S →ₗ[ℝ] S') : σ.CompletedLevel j →L[ℝ] σ'.CompletedLevel k :=
  if h : ∃ T : σ.CompletedLevel j →L[ℝ] σ'.CompletedLevel k, ∀ u, T (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) then h.choose else 0
open Classical in
def bilinearExtension (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (i j k : ℕ) (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') :
    σ.CompletedLevel i →L[ℝ] σ'.CompletedLevel j →L[ℝ] σ''.CompletedLevel k :=
  if h : ∃ T : σ.CompletedLevel i →L[ℝ] σ'.CompletedLevel j →L[ℝ] σ''.CompletedLevel k, ∀ u v, T (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel k (Q u v)
  then h.choose else 0
def inclusion (σ : InnerProductScale S) (j k : ℕ) : σ.CompletedLevel j →L[ℝ] σ.CompletedLevel k := σ.continuousExtension σ j k LinearMap.id
def HasWeakRegularity (σ : InnerProductScale S) (σ' : InnerProductScale S') (Ps : S' →ₗ[ℝ] S) : Prop := ∀ (k : ℕ) (w : σ.CompletedLevel k) (h : σ'.CompletedLevel k),
  (∀ v : S', ⟪σ.inclusion k 0 w, σ.toCompletedLevel 0 (Ps v)⟫ = ⟪σ'.inclusion k 0 h, σ'.toCompletedLevel 0 v⟫) →
  ∃ y : σ.CompletedLevel (k + 1), σ.inclusion (k + 1) k y = w
structure HasEllipticEstimate (σ : InnerProductScale S) (σ' : InnerProductScale S') (P : S →ₗ[ℝ] S') (Ps : S' →ₗ[ℝ] S) : Prop where
  inner_apply_eq_inner_adjoint : ∀ u v, σ'.innerForm 0 (P u) v = σ.innerForm 0 u (Ps v)
  bounded_succ : ∀ k, σ.IsBoundedLinear σ' (k + 1) k P
  adjoint_bounded_succ : ∀ k, σ'.IsBoundedLinear σ (k + 1) k Ps
  norm_succ_le : ∀ k, ∃ C, ∀ u, σ.levelNorm (k + 1) u ≤ C * (σ'.levelNorm k (P u) + σ.levelNorm k u)
structure IsOverdeterminedElliptic (σ : InnerProductScale S) (σ' : InnerProductScale S') (P : S →ₗ[ℝ] S') (Ps : S' →ₗ[ℝ] S) : Prop
    extends HasEllipticEstimate σ σ' P Ps where
  weak_regularity : σ.HasWeakRegularity σ' Ps
structure IsElliptic (σ : InnerProductScale S) (σ' : InnerProductScale S') (P : S →ₗ[ℝ] S') (Ps : S' →ₗ[ℝ] S) : Prop where
  overdetermined_elliptic : IsOverdeterminedElliptic σ σ' P Ps
  adjoint_overdetermined_elliptic : IsOverdeterminedElliptic σ' σ Ps P
structure IsOrderZeroWithAdjoint (σ : InnerProductScale S) (σ' : InnerProductScale S') (K : S →ₗ[ℝ] S') (Ks : S' →ₗ[ℝ] S) : Prop where
  inner_apply_eq_inner_adjoint : ∀ u v, σ'.innerForm 0 (K u) v = σ.innerForm 0 u (Ks v)
  bounded : ∀ k, σ.IsBoundedLinear σ' k k K
  adjoint_bounded : ∀ k, σ'.IsBoundedLinear σ k k Ks
structure IsAdaptedMollifier (σ : InnerProductScale S) (σ' : InnerProductScale S') (P : S →ₗ[ℝ] S') (J Js : ℕ → S →ₗ[ℝ] S)
    (J' Js' : ℕ → S' →ₗ[ℝ] S') : Prop where
  inner_mollifier_eq_inner_adjoint : ∀ n u v, σ.innerForm 0 (J n u) v = σ.innerForm 0 u (Js n v)
  inner_target_apply_eq_inner_adjoint : ∀ n u v, σ'.innerForm 0 (J' n u) v = σ'.innerForm 0 u (Js' n v)
  smoothing : ∀ n m, σ.IsBoundedLinear σ 0 m (J n)
  isBoundedLinear_targetMollifier : ∀ n m, σ'.IsBoundedLinear σ' 0 m (J' n)
  norm_apply_le : ∀ k, ∃ C, ∀ n u, σ.levelNorm k (J n u) ≤ C * σ.levelNorm k u
  norm_target_apply_le : ∀ k, ∃ C, ∀ n u, σ'.levelNorm k (J' n u) ≤ C * σ'.levelNorm k u
  tendsto_norm_apply_sub : ∀ u, Tendsto (fun n => σ.levelNorm 0 (J n u - u)) atTop (𝓝 0)
  norm_commutator_le : ∀ k, ∃ C, ∀ n u, σ'.levelNorm k (P (J n u) - J' n (P u)) ≤ C * σ.levelNorm k u
end InnerProductScale
end MonopoleEquations
