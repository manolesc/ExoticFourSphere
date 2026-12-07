import Mathlib
noncomputable section
namespace MonopoleEquations.CompletedLevelExtension
open UniformSpace

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem completion_ext (T T' : Completion E →L[ℝ] F) (h : ∀ a : E, T a = T' a) : T = T' := by
  ext x
  exact Completion.induction_on x (isClosed_eq T.continuous T'.continuous) h

theorem completion_opNorm_le (T : Completion E →L[ℝ] F) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ a : E, ‖T a‖ ≤ C * ‖a‖) : ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC (fun x => ?_)
  refine Completion.induction_on x
    (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)) (fun a => ?_)
  rw [Completion.norm_coe]
  exact h a

theorem denseRange_toComplL : DenseRange (Completion.toComplL (𝕜 := ℝ) (E := E)) := by
  rw [Completion.coe_toComplL]
  exact Completion.denseRange_coe

theorem isUniformInducing_toComplL : IsUniformInducing (Completion.toComplL (𝕜 := ℝ) (E := E)) := by
  rw [Completion.coe_toComplL]
  exact Completion.isUniformInducing_coe E

theorem exists_extension_completion [CompleteSpace F] (f : E →ₗ[ℝ] F) (C : ℝ) (h : ∀ a, ‖f a‖ ≤ C * ‖a‖) :
    ∃ T : Completion E →L[ℝ] F, ∀ a : E, T a = f a := by
  let g : E →L[ℝ] F := f.mkContinuous (max C 0) (fun a =>
    (h a).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  refine ⟨g.extend (Completion.toComplL (𝕜 := ℝ) (E := E)), fun a => ?_⟩
  have := ContinuousLinearMap.extend_eq g denseRange_toComplL isUniformInducing_toComplL a
  rw [Completion.coe_toComplL] at this
  rw [this]
  rfl

theorem exists_bilinear_extension_completion [CompleteSpace G] (Q : E →ₗ[ℝ] F →ₗ[ℝ] G) (C : ℝ)
    (h : ∀ a b, ‖Q a b‖ ≤ C * ‖a‖ * ‖b‖) :
    ∃ T : Completion E →L[ℝ] Completion F →L[ℝ] G, ∀ (a : E) (b : F), T a b = Q a b := by
  let B : E →L[ℝ] F →L[ℝ] G := Q.mkContinuous₂ (max C 0) (fun a b =>
    (h a b).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) (norm_nonneg _)))
  let B1 : Completion E →L[ℝ] F →L[ℝ] G := B.extend (Completion.toComplL (𝕜 := ℝ) (E := E))
  let B2 : Completion F →L[ℝ] Completion E →L[ℝ] G :=
    B1.flip.extend (Completion.toComplL (𝕜 := ℝ) (E := F))
  refine ⟨B2.flip, fun a b => ?_⟩
  have h2 := ContinuousLinearMap.extend_eq B1.flip denseRange_toComplL isUniformInducing_toComplL b
  have h1 := ContinuousLinearMap.extend_eq B denseRange_toComplL isUniformInducing_toComplL a
  rw [Completion.coe_toComplL] at h1 h2
  rw [ContinuousLinearMap.flip_apply, h2, ContinuousLinearMap.flip_apply, h1]
  rfl

theorem completion_bilinear_opNorm_le (T : Completion E →L[ℝ] Completion F →L[ℝ] G) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ (a : E) (b : F), ‖T a b‖ ≤ C * ‖a‖ * ‖b‖) : ‖T‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ hC (fun x y => ?_)
  refine Completion.induction_on₂ x y (isClosed_le ?_ ?_) (fun a b => ?_)
  · exact ((T.continuous.comp continuous_fst).clm_apply continuous_snd).norm
  · exact (continuous_const.mul continuous_fst.norm).mul continuous_snd.norm
  · simpa only [Completion.norm_coe] using h a b

end MonopoleEquations.CompletedLevelExtension
