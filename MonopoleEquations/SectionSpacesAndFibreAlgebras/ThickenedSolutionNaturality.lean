import MonopoleEquations.SectionSpacesAndFibreAlgebras.SolutionTransportAlongBundleIsomorphism
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
open BundleIsomorphismNaturality

theorem thickenedSolution_natural_under_isomorphism [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] [Fact DeformationOperatorLocalCalculus] [Fact WordValuesNaturalUnderIsomorphism] [Fact SourcesAreSmoothSections]
    [Fact HasSmoothOperations] : SolutionsNaturalUnderBundleIso := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 p hp hxo B₁ B₂ h H
  refine ⟨isBundleIsomorphism_symm H, fun B₃ h' H' => isBundleIsomorphism_trans H H', ?_⟩
  rintro ⟨t, c₁, γ, γF⟩ hs
  refine ⟨(isSolution_of_isBundleIsomorphism hP 𝒟 p hp hxo B₁ B₂ h H t c₁ _ γ γF hs (fun a x _ => rfl) (fun a x _ => rfl)
    (gaugeTransform_mem_smoothSections hP 𝒟 B₁ B₂ h H t c₁ hs.isSmoothConfiguration hs.matterField_mem_smoothSections)).1, ?_⟩
  rintro ⟨t₂, c₂, γ₂, γF₂⟩ hcut ⟨ht, hA, hΦ, hγ, hγF⟩
  change t₂ = t at ht
  change γ₂ = γ at hγ
  change γF₂ = γF at hγF
  subst ht hγ hγF
  exact isSolution_of_isBundleIsomorphism hP 𝒟 p hp hxo B₁ B₂ h H t₂ c₁ c₂ γ₂ γF₂ hs hA hΦ hcut

instance instFactSolutionsNaturalUnderBundleIso
    [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] [Fact DeformationOperatorLocalCalculus] [Fact WordValuesNaturalUnderIsomorphism] [Fact SourcesAreSmoothSections] [Fact HasSmoothOperations] :
    Fact SolutionsNaturalUnderBundleIso := ⟨thickenedSolution_natural_under_isomorphism⟩

end MonopoleEquations
