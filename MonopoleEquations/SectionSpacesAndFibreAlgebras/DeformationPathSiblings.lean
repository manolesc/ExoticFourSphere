import MonopoleEquations.SectionSpacesAndFibreAlgebras.OrientedExtensionRealization
import MonopoleEquations.ConnectionsAndCurvature.SubrepresentationRestriction

open scoped ContDiff Manifold

noncomputable section

namespace MonopoleEquations

theorem deformationPathSibling_of_existsDeformationPath [Fact ExistsDeformationPath] : ExistsDeformationPathOnEquivalentBundle := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 B'
  obtain ⟨-, -, h3, h4⟩ := (@Fact.out ExistsDeformationPath _) (B := B) 𝒟.metric 𝒟.coupling hP 𝒟.isSmoothFamily_metric 𝒟.contDiff_coupling
  obtain ⟨hs, h5⟩ := h4 B'.1 B'.2.1
  obtain ⟨𝒟', hM, hc, hη⟩ := h5 𝒟
  have hM' : 𝒟'.metric = B'.metric 𝒟.metric := funext hM
  obtain ⟨-, -, h3', -⟩ :=
    (@Fact.out ExistsDeformationPath _) (B := B'.1) (fun t => (𝒟.metric t).ofSameSpinTransitions B'.2.1) 𝒟.coupling hP hs 𝒟.contDiff_coupling
  refine ⟨𝒟', hM', hc, hη, ?_⟩
  intro t t' A A' hA hA' hL f
  rw [hM'] at hA hA'
  have e1 := h3 t t' (𝒟.referencePotential t) (𝒟.referencePotential t') (𝒟.isConnection_referencePotential t) (𝒟.isConnection_referencePotential t') f
  have e2 := h3' t t' A A' hA hA' f
  have e3 := hL f
  change (𝒟.metric t').topologicalCharge f (𝒟.referencePotential t') ≤ ((𝒟.metric t').ofSameSpinTransitions B'.2.1).topologicalCharge f A'
  change (𝒟.metric t).topologicalCharge f (𝒟.referencePotential t) ≤ ((𝒟.metric t).ofSameSpinTransitions B'.2.1).topologicalCharge f A at e3
  rw [← e1, ← e2]
  exact e3

instance instFactPathSiblings [Fact ExistsDeformationPath] : Fact ExistsDeformationPathOnEquivalentBundle := ⟨deformationPathSibling_of_existsDeformationPath⟩

end MonopoleEquations
