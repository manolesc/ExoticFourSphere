import MonopoleEquations.WeightedAnalysis.BilinearSectionMap
open scoped ContDiff
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane SmoothFamilyBilinearOperator

theorem standardScaleSmoothBilinearPaths_holds [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetPointwiseBound] [Fact ContinuousExtensionProperties] :
    StandardScaleSmoothBilinearPaths := by
  have hW : ScaleFunctionsProperties := Fact.out
  have hJ : ScaledJetCalculus := Fact.out
  have hT : ScaledDerivBoundedCalculus := Fact.out
  have hL : ScaledJetPointwiseBound := Fact.out
  have hE : ContinuousExtensionProperties := Fact.out
  intro W'' _ _ _ σ'' s'' hs''
  refine ⟨fun f hf k => contDiff_toCompletedLevel_of_scaledDerivBounded hW hT hE hs'' f hf k,
    fun W _ _ _ σ s hs W' _ _ _ σ' s' hs' Q β hβ hQ m j hm hj => ?_⟩
  have hg := bilinearMapsSections_of_represents Q hQ
  have hc := contDiff_of_hasDerivAt_succ (fun n t => s.bilinearExtension s' s'' m j j (bilinearSectionMap (bilinearMapsSections_iteratedParamDeriv hT hβ hg n) t))
    fun n t => hasDerivAt_bilinearExtension_bilinearSectionMap hW hJ hT hL hE hs hs' hs'' hm hj (isScaledDerivBoundedFamily_iteratedParamDeriv hβ n) (bilinearMapsSections_iteratedParamDeriv hT hβ hg n) t
  have e : (fun t => s.bilinearExtension s' s'' m j j (bilinearSectionMap (bilinearMapsSections_iteratedParamDeriv hT hβ hg 0) t)) =
      fun t => s.bilinearExtension s' s'' m j j (Q t) := funext fun t => by
    show s.bilinearExtension s' s'' m j j (bilinearSectionMap (bilinearMapsSections_of_represents Q hQ) t) = _
    rw [bilinearSectionMap_of_represents Q hQ t]
  rw [← e]
  exact hc

instance instFactStandardScaleSmoothBilinearPaths
    [Fact ScaleFunctionsProperties] [Fact ScaledJetCalculus] [Fact ScaledDerivBoundedCalculus] [Fact ScaledJetPointwiseBound] [Fact ContinuousExtensionProperties] : Fact StandardScaleSmoothBilinearPaths :=
  ⟨standardScaleSmoothBilinearPaths_holds⟩

end MonopoleEquations
