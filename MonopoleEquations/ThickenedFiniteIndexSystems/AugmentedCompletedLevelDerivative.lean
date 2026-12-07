import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningAugmentation
import MonopoleEquations.ThickenedFiniteIndexSystems.AugmentedLinearizationFiniteIndex
open scoped Topology ContDiff RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace AugmentedLinearizationSurjectivity
open InnerProductScale

section
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S'] [Fact ContinuousExtensionProperties]

lemma hasDerivAt_add_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) (s : ℝ) :
    HasDerivAt (fun s : ℝ => a + s • b) b s := by
  simpa using ((hasDerivAt_id s).smul_const b).const_add a

lemma inclusion_toCompletedLevel (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) : σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u := by
  obtain ⟨-, -, -, -, -, c6, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S σ j k
  exact (c6 h).1 u

lemma toCompletedLevel_injective (σ : InnerProductScale S) (k : ℕ) : Function.Injective (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.2.1

lemma denseRange_toCompletedLevel (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  ((Fact.out : ContinuousExtensionProperties) S σ S σ k k).2.2.1

lemma continuousExtension_toCompletedLevel {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'} (hP : σ.IsBoundedLinear σ' j k P) (u : S) :
    σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) := by
  obtain ⟨-, -, -, -, -, -, -, c8, -⟩ := (Fact.out : ContinuousExtensionProperties) S σ S' σ' j k
  exact c8 P hP u

lemma fderiv_toCompletedLevel_of_hasDirectionalDeriv [Fact InclusionProperties] (σX : InnerProductScale S) (σ' : InnerProductScale S') (hg' : σ'.IsAdmissible) {m k : ℕ}
    {f : σX.CompletedLevel m → σ'.CompletedLevel k} {f' : σX.CompletedLevel m →L[ℝ] σ'.CompletedLevel k} {g : S → S'} {u v : S} {y' : S'}
    (hf : HasFDerivAt f f' (σX.toCompletedLevel m u)) (hfg : ∀ w, f (σX.toCompletedLevel m w) = σ'.toCompletedLevel k (g w))
    (hg : σ'.HasDirectionalDerivAtLevelZero g u v y') : f' (σX.toCompletedLevel m v) = σ'.toCompletedLevel k y' := by
  have h1 : HasDerivAt (fun s : ℝ => f (σX.toCompletedLevel m u + s • σX.toCompletedLevel m v)) (f' (σX.toCompletedLevel m v)) 0 :=
    hf.comp_hasDerivAt_of_eq 0 (hasDerivAt_add_smul (σX.toCompletedLevel m u) (σX.toCompletedLevel m v) 0) (by simp)
  have h2 := (σ'.inclusion k 0).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have e : (fun s : ℝ => σ'.inclusion k 0 (f (σX.toCompletedLevel m u + s • σX.toCompletedLevel m v))) =
      fun s : ℝ => σ'.toCompletedLevel 0 (g (u + s • v)) := by
    funext s
    rw [← map_smul, ← map_add, hfg, inclusion_toCompletedLevel σ' (Nat.zero_le k)]
  have h2' : HasDerivAt (fun s : ℝ => σ'.toCompletedLevel 0 (g (u + s • v))) (σ'.inclusion k 0 (f' (σX.toCompletedLevel m v))) 0 := by
    rw [← e]; exact h2
  have h3 := h2'.unique hg
  rw [← inclusion_toCompletedLevel σ' (Nat.zero_le k) y'] at h3
  exact ((Fact.out : InclusionProperties) S' σ').1 hg'.hasInjectiveInclusion k 0 (Nat.zero_le k) h3

lemma fderiv_toCompletedLevel_of_hasDerivAt {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (σX : InnerProductScale S) {m : ℕ}
    {f : σX.CompletedLevel m → A} {f' : σX.CompletedLevel m →L[ℝ] A} {g : S → A} {u v : S} {c' : A}
    (hf : HasFDerivAt f f' (σX.toCompletedLevel m u)) (hfg : ∀ w, f (σX.toCompletedLevel m w) = g w)
    (hg : HasDerivAt (fun s : ℝ => g (u + s • v)) c' 0) : f' (σX.toCompletedLevel m v) = c' := by
  have h1 : HasDerivAt (fun s : ℝ => f (σX.toCompletedLevel m u + s • σX.toCompletedLevel m v)) (f' (σX.toCompletedLevel m v)) 0 :=
    hf.comp_hasDerivAt_of_eq 0 (hasDerivAt_add_smul (σX.toCompletedLevel m u) (σX.toCompletedLevel m v) 0) (by simp)
  have e : (fun s : ℝ => f (σX.toCompletedLevel m u + s • σX.toCompletedLevel m v)) = fun s : ℝ => g (u + s • v) := by
    funext s
    rw [← map_smul, ← map_add, hfg]
  rw [e] at h1
  exact h1.unique hg
end

lemma coordinateProjection_apply {q N : ℕ} (ix : Fin q → Fin N) (v : RealCoordinateSpace N) (j : Fin q) :
    ThickeningData.constraintProjection.coordinateProjection ix v j = v (ix j) := by
  simp [ThickeningData.constraintProjection.coordinateProjection]

end AugmentedLinearizationSurjectivity
end MonopoleEquations
