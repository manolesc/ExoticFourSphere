import MonopoleEquations.WeightedAnalysis.CompletedPerturbationAction
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open CompletedPerturbation

theorem perturbationExtendsToCompletion_holds [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact SliceCompletionAdmissible] : PerturbationExtendsToCompletion := by
  intro SX SY SL SV SA ST _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 hV J G _ 𝒢 val hR hJ
  have hG : 𝒢.IsAdmissible := ((Fact.out : SliceCompletionAdmissible) SX SY SL SV SA ST 𝒮 hV 7 le_rfl J G 𝒢 val hR).2 hJ
  refine ⟨fun N DN hN => ⟨⟨contDiffOn_completedPerturbation 𝒮 hN.extendsSmoothly, fun t x g _ => completedPerturbation_action 𝒮 hV hR hN t g x,
      fun t x _ => isFiniteRankLimit_fderiv_completedPerturbation 𝒮 hV hN.extendsSmoothly t x⟩, fun t u => completedPerturbation_toCompletedLevel 𝒮 hN.extendsSmoothly t u,
      fun t u v m hm => fderiv_smoothExtension_eq 𝒮.configScale 𝒮.equationScale N hV.isAdmissible_equation hN.extendsSmoothly DN hN.exists_separating_deriv t u v m hm⟩,
    fun O hO => ⟨⟨isOpen_completedDomain 𝒮 O, fun t x g hx => action_mem_completedDomain 𝒮 hV hR hG hO t x g hx⟩, mk_toCompletedLevel_mem_completedDomain_iff 𝒮 hO⟩⟩

instance instFactPerturbationExtendsToCompletion
    [Fact ContinuousExtensionProperties] [Fact InclusionProperties] [Fact ApproximableIsClosedIdeal] [Fact SliceCompletionAdmissible] : Fact PerturbationExtendsToCompletion :=
  ⟨perturbationExtendsToCompletion_holds⟩
end MonopoleEquations
