import MonopoleEquations.WeightedAnalysis.RealizationBoundedExtension
import MonopoleEquations.WeightedAnalysis.RealizationLinearizedEquation

noncomputable section
namespace MonopoleEquations
open RealizationFormulas

theorem sliceCompletionValues [Fact ContinuousExtensionProperties] : SliceCompletionValues := by
  intro SX SY SL SW SA ST _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 hV k hk J G _ 𝒢 val hR
  refine ⟨fun g hg => exists_val_eq_of_mem_gaugeGroup hR g hg, fun g γ hγ => ⟨mem_gaugeGroup_of_val_eq hV hk hR hγ, action_toCompletedLevel_of_val_eq hV hk hR hγ,
    configurationAction_eq_continuousExtension hV hk hR hγ, equationAction_eq_continuousExtension hV hk hR hγ, gaugeFixingAction_eq_continuousExtension hV hk hR hγ, actsTrivially_iff hV hk hR hγ⟩,
    fun t x ξ => infinitesimalAction_apply hV hk hR t x ξ, fun t x v => linearizedEquation_apply hR t x v, fun t u => ⟨fieldEquation_toCompletedLevel hV hk hR t u,
    (isBoundedLinear_infinitesimalAction_and_extension_eq hV hk t u).1, (isBoundedLinear_equationDeriv_and_extension_eq hV hk t u).1, (isBoundedLinear_gaugeFixing_and_extension_eq hV hk t u).1, ?_, linearizedEquation_toCompletedLevel hV hk hR t u, ?_⟩⟩
  · rw [infinitesimalAction_eq hV hk hR, (isBoundedLinear_infinitesimalAction_and_extension_eq hV hk t u).2]
  · rw [hR.gaugeFixing_eq, (isBoundedLinear_gaugeFixing_and_extension_eq hV hk t u).2]

instance instFactSliceCompletionValues [Fact ContinuousExtensionProperties] : Fact SliceCompletionValues := ⟨sliceCompletionValues⟩

end MonopoleEquations
