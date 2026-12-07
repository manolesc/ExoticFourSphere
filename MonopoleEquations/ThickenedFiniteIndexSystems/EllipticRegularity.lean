import MonopoleEquations.ThickenedFiniteIndexSystems.InnerProductScale
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace InnerProductScale
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
def IsEquivalent (σ τ : InnerProductScale S) : Prop := ∀ k, σ.IsBoundedLinear τ k k LinearMap.id ∧ τ.IsBoundedLinear σ k k LinearMap.id
def algebraicIndex (P : S →ₗ[ℝ] S') : ℤ :=
  (Module.finrank ℝ (LinearMap.ker P) : ℤ) - Module.finrank ℝ (S' ⧸ LinearMap.range P)
structure HasEllipticRegularity (σ : InnerProductScale S) (σ' : InnerProductScale S') (d : ℕ) (P : S →ₗ[ℝ] S') : Prop where
  isBoundedLinear : ∀ k, σ.IsBoundedLinear σ' (k + d) k P
  isFiniteIndex_and_index_eq : ∀ k, IsFiniteIndex (σ.continuousExtension σ' (k + d) k P) ∧ index (σ.continuousExtension σ' (k + d) k P) = algebraicIndex P
  exists_inclusion_eq_of_extension_eq_inclusion : ∀ k (x : σ.CompletedLevel (k + d)) (y : σ'.CompletedLevel (k + 1)), σ.continuousExtension σ' (k + d) k P x = σ'.inclusion (k + 1) k y →
    ∃ z : σ.CompletedLevel (k + 1 + d), σ.inclusion (k + 1 + d) (k + d) z = x
end InnerProductScale
open InnerProductScale

def ContinuousExtensionProperties : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'), ∀ j k : ℕ,
  (∀ u, ‖σ.toCompletedLevel k u‖ = σ.levelNorm k u) ∧ (∀ u v, ⟪σ.toCompletedLevel k u, σ.toCompletedLevel k v⟫ = σ.innerForm k u v) ∧ DenseRange (σ.toCompletedLevel k) ∧
  Function.Injective (σ.toCompletedLevel k) ∧ (∀ u, k ≤ j → σ.levelNorm k u ≤ σ.levelNorm j u) ∧
  (k ≤ j → (∀ u, σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u) ∧ ‖σ.inclusion j k‖ ≤ 1 ∧ DenseRange (σ.inclusion j k)) ∧
  σ.inclusion k k = 1 ∧
  (∀ P : S →ₗ[ℝ] S', σ.IsBoundedLinear σ' j k P → ∀ u, σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u)) ∧
  (∀ (P : S →ₗ[ℝ] S') (C : ℝ), 0 ≤ C → (∀ u, σ'.levelNorm k (P u) ≤ C * σ.levelNorm j u) → ‖σ.continuousExtension σ' j k P‖ ≤ C) ∧
  (∀ (P : S →ₗ[ℝ] S') (T : σ.CompletedLevel j →L[ℝ] σ'.CompletedLevel k), (∀ u, T (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u)) →
    σ.IsBoundedLinear σ' j k P ∧ σ.continuousExtension σ' j k P = T) ∧
  (∀ (P P' : S →ₗ[ℝ] S') (c : ℝ), σ.IsBoundedLinear σ' j k P → σ.IsBoundedLinear σ' j k P' → σ.IsBoundedLinear σ' j k (P + c • P') ∧
    σ.continuousExtension σ' j k (P + c • P') = σ.continuousExtension σ' j k P + c • σ.continuousExtension σ' j k P') ∧
  (∀ (S'' : Type) [AddCommGroup S''] [Module ℝ S''] (σ'' : InnerProductScale S''), ∀ (l : ℕ),
    (∀ (P : S →ₗ[ℝ] S') (R : S' →ₗ[ℝ] S''), σ.IsBoundedLinear σ' j k P → σ'.IsBoundedLinear σ'' k l R →
      σ.IsBoundedLinear σ'' j l (R ∘ₗ P) ∧ σ.continuousExtension σ'' j l (R ∘ₗ P) = σ'.continuousExtension σ'' k l R ∘L σ.continuousExtension σ' j k P) ∧
    (∀ Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'', σ.IsBoundedBilinear σ' σ'' j k l Q →
      ∀ u v, σ.bilinearExtension σ' σ'' j k l Q (σ.toCompletedLevel j u) (σ'.toCompletedLevel k v) = σ''.toCompletedLevel l (Q u v)) ∧
    (∀ (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (C : ℝ), 0 ≤ C →
      (∀ u v, σ''.levelNorm l (Q u v) ≤ C * σ.levelNorm j u * σ'.levelNorm k v) → ‖σ.bilinearExtension σ' σ'' j k l Q‖ ≤ C))
def InclusionProperties : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  (σ.HasInjectiveInclusion → ∀ j k, k ≤ j → Function.Injective (σ.inclusion j k)) ∧
  (σ.HasCompactEmbedding → ∀ j k, k < j → IsFiniteRankLimit (σ.inclusion j k)) ∧
  (σ.HasInjectiveInclusion → σ.IsCompleteAllLevels → ∀ k (x : σ.CompletedLevel k), (∀ m, k ≤ m → ∃ y : σ.CompletedLevel m, σ.inclusion m k y = x) →
    ∃ s, σ.toCompletedLevel k s = x) ∧
  (∀ j k (C : ℝ), k ≤ j → IsClosed (σ.inclusion j k '' Metric.closedBall 0 C))
def MollifierWeakRegularity : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'), ∀ (P : S →ₗ[ℝ] S') (Ps : S' →ₗ[ℝ] S)
  (J Js : ℕ → S →ₗ[ℝ] S) (J' Js' : ℕ → S' →ₗ[ℝ] S'), σ.HasInjectiveInclusion → σ'.HasInjectiveInclusion → HasEllipticEstimate σ σ' P Ps →
  IsAdaptedMollifier σ σ' P J Js J' Js' → σ.HasWeakRegularity σ' Ps
def EllipticRangeKernelDecomposition : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'),
  ∀ (P : S →ₗ[ℝ] S') (Ps : S' →ₗ[ℝ] S), σ.IsAdmissible → σ'.IsAdmissible →
  IsElliptic σ σ' P Ps → HasEllipticRegularity σ σ' 1 P ∧ FiniteDimensional ℝ (LinearMap.ker P) ∧
    IsCompl (LinearMap.range P) (LinearMap.ker Ps) ∧
    algebraicIndex P = (Module.finrank ℝ (LinearMap.ker P) : ℤ) - Module.finrank ℝ (LinearMap.ker Ps)
def EllipticOrderZeroPerturbation : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'),
  ∀ (P K : S →ₗ[ℝ] S') (Ps Ks : S' →ₗ[ℝ] S), σ.HasInjectiveInclusion → σ'.HasInjectiveInclusion →
  IsOrderZeroWithAdjoint σ σ' K Ks → (IsOverdeterminedElliptic σ σ' P Ps → IsOverdeterminedElliptic σ σ' (P + K) (Ps + Ks)) ∧
    (IsElliptic σ σ' P Ps → IsElliptic σ σ' (P + K) (Ps + Ks))
def HypoellipticConsequences : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'),
  ∀ (d : ℕ) (P : S →ₗ[ℝ] S'), σ.IsAdmissible → σ'.IsAdmissible →
  HasEllipticRegularity σ σ' d P →
  (∀ k (x : σ.CompletedLevel (k + d)) (f : S'), σ.continuousExtension σ' (k + d) k P x = σ'.toCompletedLevel k f → ∃ u, σ.toCompletedLevel (k + d) u = x ∧ P u = f) ∧
  FiniteDimensional ℝ (LinearMap.ker P) ∧ FiniteDimensional ℝ (S' ⧸ LinearMap.range P) ∧
  (∀ k, (σ.continuousExtension σ' (k + d) k P).IsInvertible ↔ Function.Bijective P) ∧
  (∀ k, Function.Surjective (σ.continuousExtension σ' (k + d) k P) ↔ Function.Surjective P) ∧
  (∀ k, Function.Injective (σ.continuousExtension σ' (k + d) k P) ↔ Function.Injective P) ∧
  (∀ (τ : InnerProductScale S) (τ' : InnerProductScale S'), σ.IsEquivalent τ → σ'.IsEquivalent τ' → τ.IsAdmissible ∧ τ'.IsAdmissible ∧ HasEllipticRegularity τ τ' d P)
def HypoellipticLowerOrderPerturbation : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'),
  ∀ (d : ℕ) (P K : S →ₗ[ℝ] S'), σ.IsAdmissible → σ'.IsAdmissible →
  HasEllipticRegularity σ σ' (d + 1) P → (∀ k, σ.IsBoundedLinear σ' (k + d) k K) →
  HasEllipticRegularity σ σ' (d + 1) (P + K) ∧ algebraicIndex (P + K) = algebraicIndex P ∧ ∀ k, IsFiniteRankLimit (σ.continuousExtension σ' (k + (d + 1)) k K)
def OperatorTimesAdjointHypoelliptic : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S' : Type) [AddCommGroup S'] [Module ℝ S'] (σ' : InnerProductScale S'),
  ∀ (L : Type) [AddCommGroup L] [Module ℝ L] (lam : InnerProductScale L), ∀ (T : S →ₗ[ℝ] S') (Ts : S' →ₗ[ℝ] S)
  (i : L →ₗ[ℝ] S') (p : S' →ₗ[ℝ] L), σ.IsAdmissible → σ'.IsAdmissible → lam.IsAdmissible → IsElliptic σ σ' T Ts → IsOrderZeroWithAdjoint lam σ' i p →
  (∀ ξ, p (i ξ) = ξ) →
  (∀ k, lam.IsBoundedLinear σ' (k + 1) k (T ∘ₗ Ts ∘ₗ i - i ∘ₗ p ∘ₗ T ∘ₗ Ts ∘ₗ i)) →
  (∀ k, σ'.IsBoundedLinear lam (k + 1) k (p ∘ₗ T ∘ₗ Ts - p ∘ₗ T ∘ₗ Ts ∘ₗ i ∘ₗ p)) →
  HasEllipticRegularity lam lam 2 (p ∘ₗ T ∘ₗ Ts ∘ₗ i) ∧ algebraicIndex (p ∘ₗ T ∘ₗ Ts ∘ₗ i) = 0 ∧
    LinearMap.ker (p ∘ₗ T ∘ₗ Ts ∘ₗ i) = LinearMap.ker (Ts ∘ₗ i)
def SplittingExtendsToCompletedLevel : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℝ S] (σ : InnerProductScale S),
  ∀ (S₁ : Type) [AddCommGroup S₁] [Module ℝ S₁] (σ₁ : InnerProductScale S₁),
  ∀ (S₂ : Type) [AddCommGroup S₂] [Module ℝ S₂] (σ₂ : InnerProductScale S₂),
  ∀ (k : ℕ) (p₁ : S →ₗ[ℝ] S₁) (p₂ : S →ₗ[ℝ] S₂)
  (i₁ : S₁ →ₗ[ℝ] S) (i₂ : S₂ →ₗ[ℝ] S), σ.IsBoundedLinear σ₁ k k p₁ → σ.IsBoundedLinear σ₂ k k p₂ → σ₁.IsBoundedLinear σ k k i₁ →
  σ₂.IsBoundedLinear σ k k i₂ → (∀ u, i₁ (p₁ u) + i₂ (p₂ u) = u) → (∀ u, p₁ (i₁ u) = u) → (∀ u, p₂ (i₂ u) = u) →
  (∀ u, p₁ (i₂ u) = 0) → (∀ u, p₂ (i₁ u) = 0) →
  ∃ e : σ.CompletedLevel k ≃L[ℝ] (σ₁.CompletedLevel k × σ₂.CompletedLevel k), (∀ x, e x = (σ.continuousExtension σ₁ k k p₁ x, σ.continuousExtension σ₂ k k p₂ x)) ∧
    ∀ y z, e.symm (y, z) = σ₁.continuousExtension σ k k i₁ y + σ₂.continuousExtension σ k k i₂ z
end MonopoleEquations
