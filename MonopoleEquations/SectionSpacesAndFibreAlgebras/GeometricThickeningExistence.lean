import MonopoleEquations.SectionSpacesAndFibreAlgebras.ProjectionSectionMapsExistence
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
open SectionMapExistence

theorem exists_geometricThickening [Fact LocalOperatorsExist] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] [Fact ExistsCoordinateScale] [Fact VolumeDensityRatioWeight] [Fact ExistsWordValueLift]
    [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] [Fact DeformationOperatorGlobalProperties] [Fact PrincipalSymbolEquivariance] : GeometricThickeningExists := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 p hp
  obtain ⟨vX, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  have hB : B.HasOrthogonalAssociatedCocycles B.negativeActionCocycle := ‹Fact HasAssociatedBundleCocycles›.out B.negativeActionCocycle hP
  obtain ⟨vW, ⟨Tf, hTf⟩, ⟨TUF, hTUF⟩, ⟨TiM, hTiM⟩⟩ := exists_projection_sectionMaps B hP (𝒟.metric 0)
  obtain ⟨σM, cM, lM⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ _ hB.negativeActionCocycle_isOrthogonalCocycle).1 (𝒟.metric 0).frameGeometry
  obtain ⟨σP, cP, -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ _ hB.positiveActionCocycle_isOrthogonalCocycle).1 (𝒟.metric 0).frameGeometry
  obtain ⟨σX, cX, -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ _ vX).1 (𝒟.metric 0).frameGeometry
  obtain ⟨σW, cW, -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ _ vW).1 (𝒟.metric 0).frameGeometry
  obtain ⟨⟨QM, hQM⟩, ⟨QP, hQP⟩⟩ := exists_fibreAlgebra_action_sections B hP
  obtain ⟨Qβ, hQβ⟩ := exists_adjointSymbol_sectionBilinearMap B hP
  obtain ⟨w, hw, -⟩ := (Fact.out : VolumeDensityRatioWeight) X 𝒜 r s V P hP B 𝒟 V B.negativeActionCocycle hB.negativeActionCocycle_isOrthogonalCocycle
  choose D0 hD0 using fun t => exists_chiralOperatorAdjoint_sectionMap B hP (𝒟.metric t) (𝒟.isConnection_referencePotential t)
  choose F hF using fun i => (Fact.out : ExistsWordValueLift) X 𝒜 r s V P hP B 𝒟 p.shift hp.1 σX σW cX cW (p.word i)
    (hp.2.1 i)
  refine ⟨⟨σM, σP, QM, QP, ⟨D0, Qβ⟩, fun i t u => Tf (F i t u), fun i t u => TUF (F i t u), TiM, w⟩,
    ⟨cM, cP, lM, hw, hQM, hQP, hD0, hQβ, fun i t u a x hx => ?_, fun i t u a x hx => ?_, hTiM⟩⟩
  · change (Tf (F i t u)).1 a x = _
    rw [hTf _ a x hx, (hF i).eqOn_wordValue t u a hx]
  · change (TUF (F i t u)).1 a x = _
    rw [hTUF _ a x hx, (hF i).eqOn_wordValue t u a hx]

instance instFactExistsGeometricThickening
    [Fact LocalOperatorsExist] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] [Fact ExistsCoordinateScale] [Fact VolumeDensityRatioWeight] [Fact ExistsWordValueLift]
    [Fact HasSmoothOperations] [Fact HasAssociatedBundleCocycles] [Fact DeformationOperatorGlobalProperties] [Fact PrincipalSymbolEquivariance] : Fact GeometricThickeningExists := ⟨exists_geometricThickening⟩
end MonopoleEquations
