import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedLevelLinearExtension
noncomputable section
namespace MonopoleEquations.CompletedLevelExtension
open UniformSpace InnerProductScale

variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

def levelBilinearMap (σ : InnerProductScale S) (σ' : InnerProductScale S') (i j : ℕ) {X : Type} [AddCommGroup X] [Module ℝ X]
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] X) : σ.Level i →ₗ[ℝ] σ'.Level j →ₗ[ℝ] X where
  toFun u := levelLinearMap σ' j (Q u)
  map_add' u v := by
    ext w; exact LinearMap.congr_fun (Q.map_add u v) w
  map_smul' c u := by
    ext w; exact LinearMap.congr_fun (Q.map_smul c u) w

theorem exists_extension_of_isBoundedBilinear (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (i j l : ℕ)
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (h : σ.IsBoundedBilinear σ' σ'' i j l Q) :
    ∃ T : σ.CompletedLevel i →L[ℝ] σ'.CompletedLevel j →L[ℝ] σ''.CompletedLevel l,
      ∀ u v, T (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel l (Q u v) := by
  obtain ⟨C, hC⟩ := h
  have key : ∀ u v, ‖σ''.toCompletedLevel l (Q u v)‖ ≤ C * ‖toLevel σ i u‖ * ‖toLevel σ' j v‖ := by
    intro u v; rw [norm_toCompletedLevel, norm_toLevel, norm_toLevel]; exact hC u v
  obtain ⟨T, hT⟩ := exists_bilinear_extension_completion (levelBilinearMap σ σ' i j (Q.compr₂ (σ''.toCompletedLevel l))) C (fun a b => key a b)
  exact ⟨T, fun u v => hT u v⟩

theorem bilinearExtension_toCompletedLevel (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (i j l : ℕ)
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (h : σ.IsBoundedBilinear σ' σ'' i j l Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' i j l Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v) = σ''.toCompletedLevel l (Q u v) := by
  have h' := exists_extension_of_isBoundedBilinear σ σ' σ'' i j l Q h
  unfold InnerProductScale.bilinearExtension; rw [dif_pos h']; exact h'.choose_spec u v

theorem norm_bilinearExtension_le (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (i j l : ℕ)
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ u v, σ''.levelNorm l (Q u v) ≤ C * σ.levelNorm i u * σ'.levelNorm j v) :
    ‖σ.bilinearExtension σ' σ'' i j l Q‖ ≤ C := by
  have key : ∀ u v, ‖σ.bilinearExtension σ' σ'' i j l Q (σ.toCompletedLevel i u) (σ'.toCompletedLevel j v)‖ ≤
      C * ‖toLevel σ i u‖ * ‖toLevel σ' j v‖ := by
    intro u v; rw [bilinearExtension_toCompletedLevel σ σ' σ'' i j l Q ⟨C, h⟩ u v, norm_toCompletedLevel, norm_toLevel, norm_toLevel]; exact h u v
  exact completion_bilinear_opNorm_le _ C hC (fun a b => key a b)

end MonopoleEquations.CompletedLevelExtension
