import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedLevelBilinearExtension
noncomputable section
namespace MonopoleEquations
open InnerProductScale CompletedLevelExtension

theorem continuousExtensionProperties : ContinuousExtensionProperties := by
  intro S _ _ σ S' _ _ σ' j k
  refine ⟨norm_toCompletedLevel σ k, inner_toCompletedLevel σ k, denseRange_toCompletedLevel σ k, toCompletedLevel_injective σ k, fun u h => levelNorm_le_of_le σ h u,
    fun hkj => ?_, ?_, fun P hP => continuousExtension_toCompletedLevel σ σ' j k P hP,
    fun P C hC h => norm_continuousExtension_le σ σ' j k P C hC h, fun P T hT => isBoundedLinear_and_continuousExtension_eq σ σ' j k P T hT,
    ?_, ?_⟩
  · have hB : σ.IsBoundedLinear σ j k LinearMap.id := ⟨1, fun u => by simpa using levelNorm_le_of_le σ hkj u⟩
    have hι : ∀ u, σ.inclusion j k (σ.toCompletedLevel j u) = σ.toCompletedLevel k u := fun u => continuousExtension_toCompletedLevel σ σ j k _ hB u
    refine ⟨hι, norm_continuousExtension_le σ σ j k _ 1 zero_le_one (fun u => by simpa using levelNorm_le_of_le σ hkj u), ?_⟩
    refine Dense.mono ?_ (denseRange_toCompletedLevel σ k)
    rintro _ ⟨u, rfl⟩
    exact ⟨σ.toCompletedLevel j u, hι u⟩
  · exact (isBoundedLinear_and_continuousExtension_eq σ σ k k LinearMap.id 1 (fun u => rfl)).2
  · intro P P' c hP hP'
    refine isBoundedLinear_and_continuousExtension_eq σ σ' j k (P + c • P') _ (fun u => ?_)
    simp [continuousExtension_toCompletedLevel σ σ' j k P hP u, continuousExtension_toCompletedLevel σ σ' j k P' hP' u]
  · intro S'' _ _ σ'' l
    refine ⟨fun P R hP hR => isBoundedLinear_and_continuousExtension_eq σ σ'' j l (R ∘ₗ P) _ (fun u => ?_),
      fun Q hQ u v => bilinearExtension_toCompletedLevel σ σ' σ'' j k l Q hQ u v,
      fun Q C hC h => norm_bilinearExtension_le σ σ' σ'' j k l Q C hC h⟩
    rw [ContinuousLinearMap.comp_apply, continuousExtension_toCompletedLevel σ σ' j k P hP u, continuousExtension_toCompletedLevel σ' σ'' k l R hR (P u)]
    rfl

instance instFactContinuousExtensionProperties : Fact ContinuousExtensionProperties := ⟨continuousExtensionProperties⟩

end MonopoleEquations
