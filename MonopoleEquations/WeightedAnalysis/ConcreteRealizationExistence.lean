import MonopoleEquations.WeightedAnalysis.CovariantDerivativeCoefficientMaps
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath EquationCoefficientMaps

theorem existsModel_of_properties [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact CoefficientsScaledBoundedEquivariant] [Fact NormalisedOperatorAtReference] [Fact FieldComponentProperties]
    [Fact SymbolComplexStructureProperties] [Fact TipParallelSectionProperties] [Fact ExistsFibreAlgebraOperations] [Fact CovariantDerivExplicitForm] [Fact QuadraticTermForm] [Fact ExistsStandardScale] [Fact StandardScaleOperatorBounds]
    [Fact StandardScaleBilinearBounds] : ExistsConcreteRealization := by
  intro D hD
  obtain ⟨sX, hsX⟩ := (Fact.out : ExistsStandardScale) FieldSpace fieldNegationSymmetry
  obtain ⟨sY, hsY⟩ := (Fact.out : ExistsStandardScale) EquationSpace equationNegationSymmetry
  obtain ⟨sM, hsM⟩ := (Fact.out : ExistsStandardScale) GaugeAlgebra gaugeNegationSymmetry
  obtain ⟨sA, hsA⟩ := (Fact.out : ExistsStandardScale) ModelFibreAlgebra fibreNegationSymmetry
  obtain ⟨sT, hsT⟩ := (Fact.out : ExistsStandardScale) FibreTensorSpace fibreTensorNegationSymmetry
  obtain ⟨mul, st, j, jl, ρL, hmul, hst, hj, hjl, hρL⟩ := (Fact.out : ExistsFibreAlgebraOperations) D hD
  obtain ⟨ρX, hρX⟩ := exists_fieldRepresentation_bilinear D hD
  obtain ⟨ρY, hρY⟩ := exists_equationRepresentation_bilinear D hD
  obtain ⟨ρM, hρM⟩ := exists_gaugeAdjoint_bilinear D hD
  obtain ⟨b, hb⟩ := exists_tensorFieldPairing_bilinear D hD
  obtain ⟨r, hr⟩ := exists_fibreAlgebraMulLeft_bilinear D hD
  obtain ⟨l, hl⟩ := exists_fibreAlgebraMulRight_bilinear D hD
  obtain ⟨nab, hnab⟩ := exists_covariantDeriv_linear D hD sA hsA sT hsT
  obtain ⟨f, hf⟩ := exists_fieldEquations_section D hD
  obtain ⟨P, hP⟩ := exists_linearizedEquations_linearMap D hD sX hsX sY hsY
  obtain ⟨Dm, hDm⟩ := exists_gaugeFixingCondition_linearMap D hD sX hsX sM hsM
  obtain ⟨Q, hQ⟩ := exists_equationQuadraticPart_bilinearMap D hD sX hsX sY hsY
  obtain ⟨E, hE⟩ := exists_gaugeFixingQuadratic_bilinearMap D hD sX hsX sM hsM
  let one : D.FibreAlgebraSectionSpace := (WithLp.toLp 2 (1, 0), 0)
  exact ⟨⟨sX, sY, (InnerProductScale.ofInnerProductSpace D.gaugeAlgebraLimitSubspace).orthogonalProd sM, sM, (InnerProductScale.ofInnerProductSpace (OrthogonalSum ℝ D.fibreAlgebraLimitSubspace)).orthogonalProd sA, sT, one, mul, st,
    {g | scalarPart g = 1 ∧ ∀ z ∈ originComplement, gaugeTransformation g z ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ fibreAlgebraFunction g z = bifundamentalDoubletFirstRep.gaugeToFibreAlgebra (gaugeTransformation g z)},
    j, jl, ρX, ρY, ρL, ρM, nab, b, r, l, f, P, Q, Dm, E⟩,
    ⟨hsX, hsY, hsM, hsT, rfl, ⟨sA, hsA, rfl⟩, ⟨rfl, rfl, rfl⟩, hmul, hst, fun _ => Iff.rfl, hj, hjl,
      hρX, hρY, hρM, hρL, hnab, hb, hr, hl, hf, hP, hQ, hDm, hE⟩⟩

instance instFactExistsConcreteRealization
    [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact CoefficientsScaledBoundedEquivariant] [Fact NormalisedOperatorAtReference] [Fact FieldComponentProperties]
    [Fact SymbolComplexStructureProperties] [Fact TipParallelSectionProperties] [Fact ExistsFibreAlgebraOperations] [Fact CovariantDerivExplicitForm] [Fact QuadraticTermForm] [Fact ExistsStandardScale] [Fact StandardScaleOperatorBounds]
    [Fact StandardScaleBilinearBounds] : Fact ExistsConcreteRealization := ⟨existsModel_of_properties⟩
end MonopoleEquations
