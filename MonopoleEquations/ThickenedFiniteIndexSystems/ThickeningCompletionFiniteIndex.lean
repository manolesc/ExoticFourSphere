import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedThickeningFiniteIndex
import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedThickeningEquivariance
open scoped Topology ContDiff RealInnerProductSpace
open Set
noncomputable section
namespace MonopoleEquations
open CompletedThickeningFiniteIndex

theorem thickeningCompletionFiniteIndexProperties [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SmoothLiftCalculus] [Fact ApproximableIsClosedIdeal] [Fact IndexStability]
    [Fact IndexCalculus] : ThickeningCompletionFiniteIndexProperties := by
  intro SX SY SL SA ST _ _ _ _ _ _ _ _ _ _ 𝒮 hV k hk J G _ 𝒢 val hR SW SP _ _ _ _ N Θ hΘ O₀ ε r T hT
  rw [kernelOperator_eq_completedKernelOperator hT, perturbation_eq_completedEvaluation hT, innerProduct_eq_completedInnerProduct hT]
  refine ⟨contDiff_completedKernelOperator Θ 𝒮 k hΘ hk, contDiff_completedEvaluation Θ 𝒮 k hΘ hk, contDiff_completedInnerProduct Θ 𝒮 k hΘ,
    fun t x => isFiniteIndex_completedKernelOperator_and_index_eq Θ 𝒮 k hΘ hk t x,
    fun t x ξ => ⟨isFiniteRankLimit_completedEvaluation Θ 𝒮 k hΘ t x, isFiniteRankLimit_fderiv_completedEvaluation Θ 𝒮 k hV hΘ hk t x ξ,
      isFiniteRankLimit_fderiv_completedKernelOperator Θ 𝒮 k hV hΘ hk t x ξ⟩, fun t x g ξ => ?_⟩
  have hmem : val g ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup) := hR.range_eq_closure ▸ mem_range_self g
  have hact : 𝒢.action t g x = completedAlgebraConfigAction 𝒮 k t (val g) x := by rw [hR.action_eq, hR.configurationAction_eq]; rfl
  have haΛ : ∀ ξ, T.extensionAction g ξ = thickeningAction Θ 𝒮 k (val g) ξ := fun ξ => hT.extensionAction_eq g ξ
  refine ⟨?_, ?_, fun η => ?_⟩
  · rw [hact, haΛ, hT.targetAction_eq]; exact completedKernelOperator_equivariant_of_mem_closure Θ 𝒮 k hV hk hΘ t (val g) hmem x ξ
  · rw [hact, haΛ, hR.equationAction_eq]; exact completedEvaluation_equivariant_of_mem_closure Θ 𝒮 k hV hk hΘ t (val g) hmem x ξ
  · rw [haΛ, haΛ]; exact completedInnerProduct_invariant_of_mem_closure Θ 𝒮 k hk hΘ t (val g) hmem ξ η

instance instFactThickeningCompletionFiniteIndexProperties
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact SmoothLiftCalculus] [Fact ApproximableIsClosedIdeal] [Fact IndexStability]
    [Fact IndexCalculus] : Fact ThickeningCompletionFiniteIndexProperties := ⟨thickeningCompletionFiniteIndexProperties⟩
end MonopoleEquations
