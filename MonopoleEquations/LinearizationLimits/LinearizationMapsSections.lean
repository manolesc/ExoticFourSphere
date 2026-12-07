import MonopoleEquations.LinearizationLimits.LinearizedEquationLinearity
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open WordCombinationLinearity

theorem linearizationMapsSections_holds [Fact WordValueDerivIsOrderZero] [Fact WordValuesAreSections] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold]
    [Fact HasAssociatedBundleCocycles] : LinearizationMapsSections := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP p z τ hp hx hc
  have hDG : DeformationOperatorGlobalProperties := @Fact.out DeformationOperatorGlobalProperties _
  have hCA : HasSmoothSectionCalculus := @Fact.out HasSmoothSectionCalculus _
  have hMA : HasSmoothOperations := @Fact.out HasSmoothOperations _
  have hVS : WordValuesAreSections := @Fact.out WordValuesAreSections _
  have hMS : IntegralPropertiesHold := @Fact.out IntegralPropertiesHold _
  have hBA : HasAssociatedBundleCocycles := @Fact.out HasAssociatedBundleCocycles _
  have hκP : B.positiveActionCocycle.IsOrthogonalCocycle := (hBA B.positiveActionCocycle hP).positiveActionCocycle_isOrthogonalCocycle
  obtain ⟨K, hK⟩ := exists_linearMap_eq_wordValueDeriv (@Fact.out WordValueDerivIsOrderZero _) hP M p z.configuration hp hc
  exact ⟨surjective_of_surjective_reduced p z M τ hp, fun u hu ξ hξ => ⟨isSmoothSection_linearizedFieldEquations hDG hVS hMA hCA hP M p z τ hp hx hc K hK hu hξ,
    isSmoothSection_linearizedAdjointEquation hDG hVS hMA hCA hP M p z hp hc K hK hu hξ, fun γ => wordCombinationDeriv_mem_smoothSections M p z.configuration K hK γ hu,
    isSmoothSection_curvatureEquationDeriv hDG hMA hCA hP hx M z.configuration hc.1 τ hu.1, fun u' hu' ξ' hξ' k =>
      ⟨linearizedFieldEquations_add_smul hDG hMS hCA hκP hP M p z τ hx hc K hK hu hu' ξ ξ' k,
        linearizedAdjointEquation_add_smul M p z K hK hu hu' hξ hξ' k⟩⟩⟩

instance instFactLinearizationIsSection
    [Fact WordValueDerivIsOrderZero] [Fact WordValuesAreSections] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] [Fact IntegralPropertiesHold]
    [Fact HasAssociatedBundleCocycles] : Fact LinearizationMapsSections := ⟨linearizationMapsSections_holds⟩

end MonopoleEquations
