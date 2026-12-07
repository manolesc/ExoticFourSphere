import MonopoleEquations.ThickenedFiniteIndexSystems.EllipticRegularity
import MonopoleEquations.ThickenedFiniteIndexSystems.CompletionExtension
open scoped RealInnerProductSpace
noncomputable section
namespace MonopoleEquations.CompletedLevelExtension
open UniformSpace InnerProductScale

variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

def toLevel (σ : InnerProductScale S) (k : ℕ) (u : S) : σ.Level k := u

theorem toCompletedLevel_apply (σ : InnerProductScale S) (k : ℕ) (u : S) :
    σ.toCompletedLevel k u = ((toLevel σ k u : σ.Level k) : Completion (σ.Level k)) := rfl

theorem norm_toLevel (σ : InnerProductScale S) (k : ℕ) (u : S) : ‖toLevel σ k u‖ = σ.levelNorm k u := by
  rw [@norm_eq_sqrt_real_inner]; rfl

theorem inner_toLevel (σ : InnerProductScale S) (k : ℕ) (u v : S) :
    ⟪toLevel σ k u, toLevel σ k v⟫ = σ.innerForm k u v := rfl

theorem norm_toCompletedLevel (σ : InnerProductScale S) (k : ℕ) (u : S) : ‖σ.toCompletedLevel k u‖ = σ.levelNorm k u := by
  rw [toCompletedLevel_apply, Completion.norm_coe, norm_toLevel]

theorem inner_toCompletedLevel (σ : InnerProductScale S) (k : ℕ) (u v : S) : ⟪σ.toCompletedLevel k u, σ.toCompletedLevel k v⟫ = σ.innerForm k u v := by
  rw [toCompletedLevel_apply, toCompletedLevel_apply, Completion.inner_coe, inner_toLevel]

theorem denseRange_toCompletedLevel (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) := by
  have := Completion.denseRange_coe (α := σ.Level k); exact this

theorem toCompletedLevel_injective (σ : InnerProductScale S) (k : ℕ) : Function.Injective (σ.toCompletedLevel k) := by
  have := Completion.coe_injective (σ.Level k); exact this

theorem inner_self_le_of_le (σ : InnerProductScale S) {k j : ℕ} (h : k ≤ j) (u : S) : σ.innerForm k u u ≤ σ.innerForm j u u := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (σ.inner_self_le_succ n u)

theorem levelNorm_le_of_le (σ : InnerProductScale S) {k j : ℕ} (h : k ≤ j) (u : S) : σ.levelNorm k u ≤ σ.levelNorm j u :=
  Real.sqrt_le_sqrt (inner_self_le_of_le σ h u)

def levelLinearMap (σ : InnerProductScale S) (j : ℕ) {X : Type} [AddCommGroup X] [Module ℝ X] (f : S →ₗ[ℝ] X) :
    σ.Level j →ₗ[ℝ] X where
  toFun u := f u
  map_add' := f.map_add
  map_smul' := f.map_smul

theorem exists_extension_of_isBoundedLinear (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (P : S →ₗ[ℝ] S')
    (h : σ.IsBoundedLinear σ' j k P) : ∃ T : σ.CompletedLevel j →L[ℝ] σ'.CompletedLevel k, ∀ u, T (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) := by
  obtain ⟨C, hC⟩ := h
  have key : ∀ u : S, ‖σ'.toCompletedLevel k (P u)‖ ≤ C * ‖toLevel σ j u‖ := fun u => by
    rw [norm_toCompletedLevel, norm_toLevel]; exact hC u
  obtain ⟨T, hT⟩ := exists_extension_completion (levelLinearMap σ j (σ'.toCompletedLevel k ∘ₗ P)) C (fun a => key a)
  exact ⟨T, fun u => hT u⟩

theorem continuousExtension_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (P : S →ₗ[ℝ] S')
    (h : σ.IsBoundedLinear σ' j k P) (u : S) : σ.continuousExtension σ' j k P (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u) := by
  have h' := exists_extension_of_isBoundedLinear σ σ' j k P h
  unfold InnerProductScale.continuousExtension; rw [dif_pos h']; exact h'.choose_spec u

theorem isBoundedLinear_and_continuousExtension_eq (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (P : S →ₗ[ℝ] S')
    (T : σ.CompletedLevel j →L[ℝ] σ'.CompletedLevel k) (hT : ∀ u, T (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (P u)) :
    σ.IsBoundedLinear σ' j k P ∧ σ.continuousExtension σ' j k P = T := by
  have hB : σ.IsBoundedLinear σ' j k P := ⟨‖T‖, fun u => by
    rw [← norm_toCompletedLevel, ← hT, ← norm_toCompletedLevel σ j u]; exact T.le_opNorm _⟩
  refine ⟨hB, completion_ext _ _ (fun a => ?_)⟩
  exact (continuousExtension_toCompletedLevel σ σ' j k P hB a).trans (hT a).symm

theorem norm_continuousExtension_le (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (P : S →ₗ[ℝ] S') (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ u, σ'.levelNorm k (P u) ≤ C * σ.levelNorm j u) : ‖σ.continuousExtension σ' j k P‖ ≤ C := by
  have key : ∀ u : S, ‖σ.continuousExtension σ' j k P (σ.toCompletedLevel j u)‖ ≤ C * ‖toLevel σ j u‖ := fun u => by
    rw [continuousExtension_toCompletedLevel σ σ' j k P ⟨C, h⟩ u, norm_toCompletedLevel, norm_toLevel]; exact h u
  exact completion_opNorm_le _ C hC (fun a => key a)

end MonopoleEquations.CompletedLevelExtension
