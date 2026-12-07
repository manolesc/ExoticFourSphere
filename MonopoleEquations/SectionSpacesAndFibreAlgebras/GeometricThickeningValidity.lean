import MonopoleEquations.SectionSpacesAndFibreAlgebras.ThickeningOperatorEquivariance
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
open ChiralAdjointCoefficients

theorem geometricThickening_valid [Fact LocalOperatorsExist] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] [Fact GeometricSystemCorrespondence] [Fact ExistsCoordinateScale] [Fact CoordinateScaleBilinearBounds] [Fact CoordinateScaleDifferentialBounds]
    [Fact ContDiffFamilyDifferentialOperator] [Fact VolumeDensityRatioWeight] [Fact ExistsWordValueLift] [Fact WordValueDerivGaugeCovariant] [Fact SmoothLiftCalculus] [Fact OperatorsWithSymbolElliptic] [Fact BundlePairAxioms]
    [Fact OperatorsWithSymbolExist] [Fact ContinuousExtensionProperties] [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] [Fact DeformationOperatorGlobalProperties] : GeometricThickeningAdmissibleWithIndex := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 𝒮 hG p hp Θ hT
  have hM : LocalOperatorsExist := Fact.out
  have hW : FibreAlgebraOperationsContinuousLinear := Fact.out
  have hCB : CoordinateScaleBilinearBounds := Fact.out
  have hCD : CoordinateScaleDifferentialBounds := Fact.out
  have hGD : GeometricSystemCorrespondence := Fact.out
  obtain ⟨hX, hY, -, hA, -, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  have hcD := ((Fact.out : BundlePairAxioms) X 𝒜 r s V P B (𝒟.metric 0) hP).1
  have hPv : B.positiveActionCocycle.IsOrthogonalCocycle := hcD.isOrthogonalCocycle_source
  have hMv : B.negativeActionCocycle.IsOrthogonalCocycle := hcD.isOrthogonalCocycle_target
  have hH := fun t => thickeningOperator_hasEllipticRegularity (Fact.out : BundlePairAxioms) (Fact.out : OperatorsWithSymbolExist) (Fact.out : OperatorsWithSymbolElliptic)
    (Fact.out : ContinuousExtensionProperties) hP hT t
  obtain ⟨hbM, hbP, hone, hmul, hsub, hbiM, heqM⟩ := thickeningRep_bounded_and_multiplicative hM hW hCB hCD hP hG hT hX hY hA hMv hPv
  obtain ⟨hpw, hws, hwp, hwi⟩ := volumeWeight_symmetric_positive_invariant hM hW (Fact.out : VolumeDensityRatioWeight) hP hG hT hMv
  obtain ⟨hlU, heqU⟩ := thickeningMaps_lift_and_equivariant hM hW (Fact.out : SmoothLiftCalculus) (Fact.out : ExistsCoordinateScale) hCD (Fact.out : ExistsWordValueLift)
    (Fact.out : WordValueDerivGaugeCovariant) hGD (Fact.out : DeformationOperatorGlobalProperties) hP hG hT hp hY hPv
  exact ⟨⟨(hH 0).1, (hH 0).2.1, hbM, hbP, hone, hmul, hsub,
      thickeningOperator_valid (Fact.out : ContDiffFamilyDifferentialOperator) hCD hCB hX hMv hPv hG.configScale_isEquivalentToCoordinateNorm hT, fun t => (hH t).2.2.1, hlU, hbiM, hpw, hws,
      hwp, hwi, thickeningOperator_equivariant hM hW hGD (Fact.out : ConnectionTransitionCovariance) (Fact.out : FieldEquationTransitionCovariance) hP hG hT hPv, heqU, heqM⟩,
    fun t => (hH t).2.2.2⟩

instance instFactGeometricSystemValid
    [Fact LocalOperatorsExist] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] [Fact GeometricSystemCorrespondence] [Fact ExistsCoordinateScale] [Fact CoordinateScaleBilinearBounds] [Fact CoordinateScaleDifferentialBounds]
    [Fact ContDiffFamilyDifferentialOperator] [Fact VolumeDensityRatioWeight] [Fact ExistsWordValueLift] [Fact WordValueDerivGaugeCovariant] [Fact SmoothLiftCalculus] [Fact OperatorsWithSymbolElliptic] [Fact BundlePairAxioms]
    [Fact OperatorsWithSymbolExist] [Fact ContinuousExtensionProperties] [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] [Fact DeformationOperatorGlobalProperties] : Fact GeometricThickeningAdmissibleWithIndex :=
  ⟨geometricThickening_valid⟩

end MonopoleEquations
