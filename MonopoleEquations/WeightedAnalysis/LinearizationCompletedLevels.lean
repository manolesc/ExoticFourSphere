import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
open scoped Topology RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace PerturbedLinearization

variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [hE : Fact ContinuousExtensionProperties]
include hE

lemma denseRange_toCompletedLevel (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.1

lemma toCompletedLevel_injective (σ : InnerProductScale S) (k : ℕ) : Function.Injective (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.2.1

lemma norm_toCompletedLevel (σ : InnerProductScale S) (k : ℕ) (u : S) : ‖σ.toCompletedLevel k u‖ = σ.levelNorm k u :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).1 u

lemma inclusion_toCompletedLevel (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) : σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u :=
  (((Fact.out : ContinuousExtensionProperties) S σ S σ j k).2.2.2.2.2.1 h).1 u

lemma inclusion_self (σ : InnerProductScale S) (k : ℕ) : σ.inclusion k k = 1 :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.2.2.2.2.1

lemma inclusion_self_apply (σ : InnerProductScale S) (k : ℕ) (x : σ.CompletedLevel k) : σ.inclusion k k x = x := by
  rw [inclusion_self]; rfl

lemma continuousExtension_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} (P : S →ₗ[ℝ] S') (h : σ.IsBoundedLinear σ' j k P) (u : S) :
    σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S' σ' j k).2.2.2.2.2.2.2.1 P h u

lemma inclusion_inclusion (σ : InnerProductScale S) {j l k : ℕ} (h1 : l ≤ j) (h2 : k ≤ l) (w : σ.CompletedLevel j) :
    σ.inclusion l k (σ.inclusion j l w) = σ.inclusion j k w := by
  refine (denseRange_toCompletedLevel σ j).induction_on w (isClosed_eq (by fun_prop) (by fun_prop)) fun u => ?_
  rw [inclusion_toCompletedLevel σ h1, inclusion_toCompletedLevel σ h2, inclusion_toCompletedLevel σ (h2.trans h1)]

lemma inclusion_injective (σ : InnerProductScale S) (hI : σ.HasInjectiveInclusion) [hF : Fact InclusionProperties] {j k : ℕ} (h : k ≤ j) :
    Function.Injective (σ.inclusion j k) :=
  ((Fact.out : InclusionProperties) S σ).1 hI j k h

lemma isBoundedLinear_add (σ : InnerProductScale S) (σ' : InnerProductScale S') {j k : ℕ} (P P' : S →ₗ[ℝ] S')
    (h : σ.IsBoundedLinear σ' j k P) (h' : σ.IsBoundedLinear σ' j k P') : σ.IsBoundedLinear σ' j k (P + P') := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine ⟨C + C', fun u => ?_⟩
  have : σ'.levelNorm k ((P + P') u) ≤ σ'.levelNorm k (P u) + σ'.levelNorm k (P' u) := by
    rw [← norm_toCompletedLevel, ← norm_toCompletedLevel, ← norm_toCompletedLevel, LinearMap.add_apply, map_add]
    exact norm_add_le _ _
  linarith [hC u, hC' u]

lemma continuousLinearMap_ext_of_toCompletedLevel {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (σ : InnerProductScale S) (k : ℕ)
    (f g : σ.CompletedLevel k →L[ℝ] Z) (h : ∀ u, f (σ.toCompletedLevel k u) = g (σ.toCompletedLevel k u)) (x : σ.CompletedLevel k) : f x = g x :=
  (denseRange_toCompletedLevel σ k).induction_on x (isClosed_eq f.continuous g.continuous) h

end PerturbedLinearization
end MonopoleEquations
