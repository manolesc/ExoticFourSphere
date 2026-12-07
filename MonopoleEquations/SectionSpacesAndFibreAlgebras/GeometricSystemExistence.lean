import MonopoleEquations.SectionSpacesAndFibreAlgebras.FibrewiseOperationSectionMaps
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
open SpinGaugeOperatorTuple

theorem geometricSystem_exists [Fact LocalOperatorsExist] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] [Fact ExistsCoordinateScale] [Fact HasSmoothOperations] [Fact HasEquivariantBundleMaps] [Fact HasSmoothSectionCalculus]
    [Fact NaturalUnderLocalIsometry] [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance] [Fact DeformationExpansion] : GeometricSystemExists := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟
  obtain ⟨vX, vY, vL, vA, vT, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  obtain ⟨σX, cX, -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ _ vX).1 (𝒟.metric 0).frameGeometry
  obtain ⟨σY, cY, -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ _ vY).1 (𝒟.metric 0).frameGeometry
  obtain ⟨σL, cL, -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ _ vL).1 (𝒟.metric 0).frameGeometry
  obtain ⟨σA, cA, -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ _ vA).1 (𝒟.metric 0).frameGeometry
  obtain ⟨σT, cT, -⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ _ vT).1 (𝒟.metric 0).frameGeometry
  obtain ⟨one, hone⟩ := exists_section_one B hP
  obtain ⟨mul, hmul⟩ := exists_sectionBilinMap_mul B hP
  obtain ⟨st, hst⟩ := exists_sectionMap_star B hP
  obtain ⟨j, hj⟩ := exists_sectionMap_infinitesimalToFibreAlgebra B hP
  obtain ⟨jl, hjl⟩ := exists_sectionMap_ofGaugeAlgebra_gaugePart B hP
  obtain ⟨ρX, hρX⟩ := exists_sectionBilinMap_actOnConfig B hP
  obtain ⟨ρY, hρY⟩ := exists_sectionBilinMap_actOnEquation B hP
  obtain ⟨ρL, hρL⟩ := exists_sectionBilinMap_adjointPart B hP
  obtain ⟨b, hb⟩ := exists_sectionBilinMap_tensorPairing B hP
  obtain ⟨rr, hr⟩ := exists_sectionBilinMap_mul_infinitesimalToFibreAlgebra B hP
  obtain ⟨l, hl⟩ := exists_sectionBilinMap_infinitesimalToFibreAlgebra_mul B hP
  obtain ⟨E, hE⟩ := exists_sectionBilinMap_gaugeFixingQuadraticPart B hP
  choose nab hnab using fun t => exists_sectionMap_fibreAlgebraCovariantDeriv hP (𝒟.metric t) (𝒟.isConnection_referencePotential t)
  choose f hf using exists_section_equationValue hP 𝒟
  choose P' hP' using fun t => (exists_sectionMaps_deformationOperator_components hP 𝒟 t).1
  choose D hD using fun t => (exists_sectionMaps_deformationOperator_components hP 𝒟 t).2
  choose Q hQ using fun t => exists_sectionBilinMap_equationQuadraticPart B hP (𝒟.metric t) (𝒟.coupling t)
  exact ⟨⟨σX, σY, σL, σA, σT, one, mul, st,
    {w | ∃ g, B.IsGaugeTransformation g ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a, w.1 a x = P.gaugeToFibreAlgebra (g a x)},
    j, jl, ρX, ρY, ρL, nab, b, rr, l, f, P', Q, D, E⟩,
    ⟨cX, cY, cL, cA, cT, hone, hmul, hst, fun _ => Iff.rfl, hj, hjl, hρX, hρY, hρL, hnab, hb, hr, hl,
      hf, hP', hQ, hD, hE⟩⟩

instance instFactExistsGeometry
    [Fact LocalOperatorsExist] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] [Fact ExistsCoordinateScale] [Fact HasSmoothOperations] [Fact HasEquivariantBundleMaps] [Fact HasSmoothSectionCalculus]
    [Fact NaturalUnderLocalIsometry] [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance] [Fact DeformationExpansion] : Fact GeometricSystemExists := ⟨geometricSystem_exists⟩
end MonopoleEquations
