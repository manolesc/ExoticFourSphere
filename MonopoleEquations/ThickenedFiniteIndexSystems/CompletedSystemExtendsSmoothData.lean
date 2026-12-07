import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedSystemRealization
import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedSystemLinearization

noncomputable section
namespace MonopoleEquations
open CompletedSystemRealization

theorem levelCompletionExtendsSmoothData_holds [Fact ContinuousExtensionProperties] : LevelCompletionExtendsSmoothData := by
  intro SX SY SL SA ST _ _ _ _ _ _ _ _ _ _ 𝒮 hV k hk J G _ 𝒢 val hR
  refine ⟨fun g hg => exists_val_eq_toCompletedLevel_of_mem_gaugeGroup hR g hg, fun g γ hγ => ⟨mem_gaugeGroup_of_val_eq hV hk hR hγ, action_toCompletedLevel_of_val_eq hV hk hR hγ,
    configurationAction_eq_continuousExtension hV hk hR hγ, equationAction_eq_continuousExtension hV hk hR hγ, gaugeFixingAction_eq_continuousExtension hV hk hR hγ, actsTrivially_iff_of_val_eq hV hk hR hγ⟩,
    fun t x ξ => infinitesimalAction_apply_eq hV hk hR t x ξ, fun t x v => linearizedEquation_apply_eq hR t x v, fun t u => ⟨fieldEquation_toCompletedLevel hV hk hR t u,
    (continuousExtension_infinitesimalAction hV hk t u).1, (continuousExtension_linearizedEquation hV hk t u).1, (continuousExtension_sliceOperator hV hk t u).1, ?_, linearizedEquation_toCompletedLevel hV hk hR t u, ?_⟩⟩
  · rw [infinitesimalAction_eq hV hk hR, (continuousExtension_infinitesimalAction hV hk t u).2]
  · rw [hR.gaugeFixing_eq, (continuousExtension_sliceOperator hV hk t u).2]

instance instFactLevelCompletionExtendsSmoothData [Fact ContinuousExtensionProperties] : Fact LevelCompletionExtendsSmoothData := ⟨levelCompletionExtendsSmoothData_holds⟩

end MonopoleEquations
