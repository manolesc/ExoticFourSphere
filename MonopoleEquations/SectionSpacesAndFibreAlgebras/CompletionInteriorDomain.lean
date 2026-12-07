import MonopoleEquations.SectionSpacesAndFibreAlgebras.SmoothCompositionAndRealizationProperties
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealizationPerturbation

section
variable {S S' S'' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']
  [AddCommGroup S''] [Module ℝ S'']

theorem ip_apply_self_le_of_le (σ : InnerProductScale S) {j k : ℕ} (h : j ≤ k) (u : S) : σ.innerForm j u u ≤ σ.innerForm k u u := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (σ.inner_self_le_succ _ u)

theorem norm_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) (u : S) : ‖σ.toCompletedLevel k u‖ = σ.levelNorm k u :=
  (hE S σ S σ k k).1 u

theorem denseRange_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (k : ℕ) : DenseRange (σ.toCompletedLevel k) :=
  (hE S σ S σ k k).2.2.1

theorem inclusion_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) {j k : ℕ} (h : k ≤ j) (u : S) :
    σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u :=
  ((hE S σ S σ j k).2.2.2.2.2.1 h).1 u

theorem ext_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (j k : ℕ) (Pm : S →ₗ[ℝ] S')
    (h : σ.IsBoundedLinear σ' j k Pm) (u : S) : σ.continuousExtension σ' j k Pm (σ.toCompletedLevel j u) = σ'.toCompletedLevel k (Pm u) :=
  (hE S σ S' σ' j k).2.2.2.2.2.2.2.1 Pm h u

theorem extBilinear_toCompletedLevel (hE : ContinuousExtensionProperties) (σ : InnerProductScale S) (σ' : InnerProductScale S') (σ'' : InnerProductScale S'') (j k l : ℕ)
    (Q : S →ₗ[ℝ] S' →ₗ[ℝ] S'') (h : σ.IsBoundedBilinear σ' σ'' j k l Q) (u : S) (v : S') :
    σ.bilinearExtension σ' σ'' j k l Q (σ.toCompletedLevel j u) (σ'.toCompletedLevel k v) = σ''.toCompletedLevel l (Q u v) :=
  ((hE S σ S' σ' j k).2.2.2.2.2.2.2.2.2.2.2 S'' σ'' l).2.1 Q h u v

def completionInteriorDomain (σ : InnerProductScale S) (m : ℕ) (O : Set (ℝ × S)) : Set (ℝ × σ.CompletedLevel m) :=
  {z | ∃ ε > 0, ∀ z' : ℝ × S, dist (z'.1, σ.toCompletedLevel m z'.2) z < ε → z' ∈ O}

theorem isOpen_completionInteriorDomain (σ : InnerProductScale S) (m : ℕ) (O : Set (ℝ × S)) : IsOpen (completionInteriorDomain σ m O) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨ε, hε, h⟩
  refine ⟨ε / 2, half_pos hε, fun z1 hz1 => ⟨ε / 2, half_pos hε, fun z' hz' => h z' ?_⟩⟩
  have := dist_triangle (z'.1, σ.toCompletedLevel m z'.2) z1 z
  rw [Metric.mem_ball] at hz1
  linarith

theorem mem_of_mem_completionInteriorDomain (σ : InnerProductScale S) (m : ℕ) (O : Set (ℝ × S)) {t : ℝ} {u : S}
    (h : (t, σ.toCompletedLevel m u) ∈ completionInteriorDomain σ m O) : (t, u) ∈ O := by
  obtain ⟨ε, hε, h⟩ := h
  exact h (t, u) (by simpa using hε)
end

end RealizationPerturbation
end MonopoleEquations
