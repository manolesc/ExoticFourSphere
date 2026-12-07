import MonopoleEquations.ThickenedFiniteIndexSystems.NormScaleInclusion
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace NormScaleExtension
open InnerProductScale

variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
variable [Fact ContinuousExtensionProperties] [Fact InclusionProperties]

theorem inclusion_injective (σ : InnerProductScale S) (hσ : σ.IsAdmissible) {j k : ℕ} (h : k ≤ j) :
    Function.Injective (σ.inclusion j k) :=
  ((Fact.out : InclusionProperties) S σ).1 hσ.hasInjectiveInclusion j k h

theorem exists_toCompletedLevel_eq_of_forall_inclusion (σ : InnerProductScale S) (hσ : σ.IsAdmissible) (k : ℕ) (x : σ.CompletedLevel k)
    (h : ∀ m, k ≤ m → ∃ y : σ.CompletedLevel m, σ.inclusion m k y = x) : ∃ s, σ.toCompletedLevel k s = x :=
  ((Fact.out : InclusionProperties) S σ).2.2.1 hσ.hasInjectiveInclusion hσ.isCompleteAllLevels k x h

variable (σ : InnerProductScale S) (σ' : InnerProductScale S') (e : ℕ) (Q : S →ₗ[ℝ] S')

theorem inclusion_continuousExtension_comm (hb : ∀ k, σ.IsBoundedLinear σ' (k + e) k Q) (k : ℕ) (z : σ.CompletedLevel (k + 1 + e)) :
    σ'.inclusion (k + 1) k (σ.continuousExtension σ' (k + 1 + e) (k + 1) Q z) =
      σ.continuousExtension σ' (k + e) k Q (σ.inclusion (k + 1 + e) (k + e) z) := by
  have h1 := continuousExtension_eq_inclusion_comp σ σ' (hb (k + 1)) (Nat.le_succ k)
  have h2 := continuousExtension_eq_comp_inclusion σ σ' (hb k) (by omega : k + e ≤ k + 1 + e)
  exact congrArg (fun T => T z) (h1.symm.trans h2)

theorem exists_smooth_preimage_of_continuousExtension_eq (hσ : σ.IsAdmissible) (hσ' : σ'.IsAdmissible) (hb : ∀ k, σ.IsBoundedLinear σ' (k + e) k Q)
    (hr : ∀ k (x : σ.CompletedLevel (k + e)) (y : σ'.CompletedLevel (k + 1)), σ.continuousExtension σ' (k + e) k Q x = σ'.inclusion (k + 1) k y →
      ∃ z : σ.CompletedLevel (k + 1 + e), σ.inclusion (k + 1 + e) (k + e) z = x)
    (k : ℕ) (x : σ.CompletedLevel (k + e)) (f : S') (hx : σ.continuousExtension σ' (k + e) k Q x = σ'.toCompletedLevel k f) :
    ∃ u, σ.toCompletedLevel (k + e) u = x ∧ Q u = f := by
  have step : ∀ n, ∃ z : σ.CompletedLevel (k + n + e), σ.inclusion (k + n + e) (k + e) z = x ∧
      σ.continuousExtension σ' (k + n + e) (k + n) Q z = σ'.toCompletedLevel (k + n) f := by
    intro n
    induction n with
    | zero =>
      refine ⟨x, ?_, hx⟩
      show σ.inclusion (k + e) (k + e) x = x
      rw [inclusion_self]; rfl
    | succ n ih =>
      obtain ⟨z, hz1, hz2⟩ := ih
      obtain ⟨z', hz'⟩ := hr (k + n) z (σ'.toCompletedLevel (k + n + 1) f)
        (by rw [hz2, inclusion_toCompletedLevel σ' (Nat.le_succ _)])
      refine ⟨z', ?_, ?_⟩
      · show σ.inclusion (k + n + 1 + e) (k + e) z' = x
        rw [← hz1, ← hz']
        exact (inclusion_inclusion σ (by omega) (by omega) z').symm
      · show σ.continuousExtension σ' (k + n + 1 + e) (k + n + 1) Q z' = σ'.toCompletedLevel (k + n + 1) f
        apply inclusion_injective σ' hσ' (Nat.le_succ (k + n))
        rw [inclusion_continuousExtension_comm σ σ' e Q hb (k + n) z', hz', hz2, inclusion_toCompletedLevel σ' (Nat.le_succ _)]
  obtain ⟨s, hs⟩ := exists_toCompletedLevel_eq_of_forall_inclusion σ hσ (k + e) x (fun m hm => by
    obtain ⟨z, hz1, -⟩ := step m
    exact ⟨σ.inclusion (k + m + e) m z, by rw [inclusion_inclusion σ hm (by omega), hz1]⟩)
  refine ⟨s, hs, toCompletedLevel_injective σ' k ?_⟩
  rw [← continuousExtension_toCompletedLevel σ σ' (hb k) s, hs, hx]

end NormScaleExtension
end MonopoleEquations
