import MonopoleEquations.SectionSpacesAndFibreAlgebras.EquationGaugeEquivariance
open scoped Quaternion RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
open AtlasGaugeEquivariance

theorem geometricSystem_equivariant [Fact GeometricSystemCorrespondence] [Fact FibreAlgebraOperationsContinuousLinear] [Fact FibreAlgebraGaugeGroupProperties] [Fact HasGaugeActionLaws] [Fact LeftRightMulIsDoubleCover]
    [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance] [Fact NaturalUnderLocalIsometry] [Fact CodiffSelfDualIdentities] : ManifoldGaugeEquivariance := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 𝒮 hG
  have hD := (Fact.out : GeometricSystemCorrespondence)
  have hW := (Fact.out : FibreAlgebraOperationsContinuousLinear)
  have hWG := (Fact.out : FibreAlgebraGaugeGroupProperties)
  have hGA : HasGaugeActionLaws := Fact.out (p := HasGaugeActionLaws)
  have hAT := (Fact.out : LeftRightMulIsDoubleCover)
  have hT := (Fact.out : ConnectionTransitionCovariance)
  have hE := (Fact.out : FieldEquationTransitionCovariance)
  have hS := (Fact.out : PrincipalSymbolEquivariance)
  have hI := (Fact.out : NaturalUnderLocalIsometry)
  have hDD := (Fact.out : CodiffSelfDualIdentities)
  exact ⟨fun t g hg h hh u => gaugeAction_mul hD hW hWG hGA hP hG t hg hh u,
    fun t g hg u => equation_gaugeAction hD hW hT hE hP hG t hg u,
    fun t g hg u v => deformationOperator_gaugeAction hD hW hAT hT hI hS hDD hP hG t hg u v,
    fun t g hg u ξ => infinitesimalAction_gaugeAction hD hW hAT hT hI hP hG t hg u ξ⟩

instance instFactGeometricSystemEquivalence
    [Fact GeometricSystemCorrespondence] [Fact FibreAlgebraOperationsContinuousLinear] [Fact FibreAlgebraGaugeGroupProperties] [Fact HasGaugeActionLaws] [Fact LeftRightMulIsDoubleCover]
    [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] [Fact PrincipalSymbolEquivariance] [Fact NaturalUnderLocalIsometry] [Fact CodiffSelfDualIdentities] : Fact ManifoldGaugeEquivariance :=
  ⟨geometricSystem_equivariant⟩

end MonopoleEquations
