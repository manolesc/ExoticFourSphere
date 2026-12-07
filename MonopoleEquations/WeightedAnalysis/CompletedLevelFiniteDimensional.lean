import MonopoleEquations.WeightedAnalysis.InnerProductScaleProperties
import MonopoleEquations.ThickenedFiniteIndexSystems.IndexContinuousExtension
open scoped Topology RealInnerProductSpace
open Filter
noncomputable section
namespace MonopoleEquations
namespace FiniteDimensionalScaleProduct
open InnerProductScale NormScaleExtension

section
variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
variable [Fact ContinuousExtensionProperties]

theorem surjective_toCompletedLevel_ofInnerProductSpace (k : ℕ) : Function.Surjective ((InnerProductScale.ofInnerProductSpace Z).toCompletedLevel k) := by
  have hd := denseRange_toCompletedLevel (InnerProductScale.ofInnerProductSpace Z) k
  have hc : IsClosed (LinearMap.range ((InnerProductScale.ofInnerProductSpace Z).toCompletedLevel k) : Set ((InnerProductScale.ofInnerProductSpace Z).CompletedLevel k)) :=
    Submodule.closed_of_finiteDimensional _
  intro x
  have hx : x ∈ closure (Set.range ((InnerProductScale.ofInnerProductSpace Z).toCompletedLevel k)) := by rw [hd.closure_range]; trivial
  rw [← LinearMap.coe_range, hc.closure_eq] at hx
  exact hx

def linearEquivCompletedLevel (k : ℕ) : Z ≃ₗ[ℝ] (InnerProductScale.ofInnerProductSpace Z).CompletedLevel k :=
  LinearEquiv.ofBijective ((InnerProductScale.ofInnerProductSpace Z).toCompletedLevel k) ⟨toCompletedLevel_injective _ k, surjective_toCompletedLevel_ofInnerProductSpace k⟩

theorem finiteDimensional_completedLevel_ofInnerProductSpace (k : ℕ) : FiniteDimensional ℝ ((InnerProductScale.ofInnerProductSpace Z).CompletedLevel k) :=
  LinearEquiv.finiteDimensional (linearEquivCompletedLevel k)

theorem finrank_completedLevel_ofInnerProductSpace (k : ℕ) : Module.finrank ℝ ((InnerProductScale.ofInnerProductSpace Z).CompletedLevel k) = Module.finrank ℝ Z :=
  (linearEquivCompletedLevel k).finrank_eq.symm

end

section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem isFiniteIndex_snd_and_index_eq_finrank [FiniteDimensional ℝ E] : IsFiniteIndex (ContinuousLinearMap.snd ℝ E F) ∧
    index (ContinuousLinearMap.snd ℝ E F) = Module.finrank ℝ E := by
  have hker : (ContinuousLinearMap.snd ℝ E F).ker = LinearMap.range (LinearMap.inl ℝ E F) := by
    rw [← LinearMap.ker_snd]; rfl
  have hran : (ContinuousLinearMap.snd ℝ E F).range = ⊤ := by
    rw [eq_top_iff]; intro y _; exact ⟨(0, y), rfl⟩
  have hk : Module.finrank ℝ (ContinuousLinearMap.snd ℝ E F).ker = Module.finrank ℝ E := by
    rw [hker]; exact LinearMap.finrank_range_of_inj LinearMap.inl_injective
  have hq : Module.finrank ℝ (F ⧸ (ContinuousLinearMap.snd ℝ E F).range) = 0 := by
    rw [hran]; exact Module.finrank_zero_of_subsingleton
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hker]; infer_instance
  · rw [hran]; exact isClosed_univ
  · rw [hran]; infer_instance
  · unfold index; rw [hk, hq]; simp

end

section
variable {S S₁ : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S₁] [Module ℝ S₁] [Fact ContinuousExtensionProperties]

theorem inclusion_comp_continuousExtension (σ₁ : InnerProductScale S₁) (τ : InnerProductScale S) (P : S₁ →ₗ[ℝ] S) (hP : ∀ k, σ₁.IsBoundedLinear τ k k P)
    {j j' : ℕ} (h : j ≤ j') (v : σ₁.CompletedLevel j') :
    τ.inclusion j' j (σ₁.continuousExtension τ j' j' P v) = σ₁.continuousExtension τ j j P (σ₁.inclusion j' j v) := by
  have h1 := continuousExtension_eq_inclusion_comp σ₁ τ (hP j') h
  have h2 := continuousExtension_eq_comp_inclusion σ₁ τ (hP j) h
  exact congrArg (fun T => T v) (h1.symm.trans h2)

end

end FiniteDimensionalScaleProduct
end MonopoleEquations
