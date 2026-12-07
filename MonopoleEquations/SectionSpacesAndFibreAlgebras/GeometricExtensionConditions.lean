import MonopoleEquations.SectionSpacesAndFibreAlgebras.PerturbedEquationSolutions
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
open WeightedPerturbationExtension

theorem geometricExtensionConditions_hold [Fact LocalOperatorsExist] [Fact FieldEquationTransitionCovariance] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds]
    [Fact CoordinateScaleBilinearBounds] [Fact SmoothLiftCalculus] [Fact SmoothExtensionClosedUnderOperations] [Fact VolumeDensityRatioWeight] [Fact GeometricSystemCorrespondence] : ExtendedEquationZeroIffSolution := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 E hE
  have hM : LocalOperatorsExist := Fact.out
  have hTE : FieldEquationTransitionCovariance := Fact.out
  have hLA : SmoothLiftCalculus := Fact.out
  have hLA2 : SmoothExtensionClosedUnderOperations := Fact.out
  have hCB : CoordinateScaleBilinearBounds := Fact.out
  obtain ⟨hX, hY, -⟩ := (Fact.out : BundleCocyclesOrthogonal) X 𝒜 r s V P hP B
  choose T hT using fun β => exists_sectionMap_sndComponentMap hM hX (hE.blocks.isEquivariantProjection β)
  choose Q hQ using fun f β => exists_sectionBilinear_quadraticTermBilinear hM hTE hP hX hY (hE.blocks.isEquivariantProjection β) f
  refine ⟨⟨weightedPerturbation 𝒟 E Q, pathConstraints 𝒟 E, isGeometricExtension_weightedPerturbation 𝒟 E hE.blocks Q hQ⟩, fun 𝒮 geo σ κ hσ => ?_⟩
  obtain ⟨rfl, rfl⟩ := eq_weightedPerturbation_of_isGeometricExtension 𝒟 E hM hY hE.blocks Q hQ hσ
  obtain ⟨σ', c', l2⟩ := ((Fact.out : ExistsCoordinateScale) X 𝒜 _ B.configCocycle hX).1 (𝒟.metric 0).frameGeometry
  obtain ⟨w, -, hw⟩ := (Fact.out : VolumeDensityRatioWeight) X 𝒜 r s V P hP B 𝒟 _ B.configCocycle hX
  obtain ⟨hw0, hw1⟩ := hw σ' c'
  have hTl : ∀ β, 𝒮.configScale.ExtendsSmoothly σ' fun _ u => T β u := fun β =>
    extendsSmoothly_of_fibrewise_linear hLA Fact.out hX 𝒮.configScale σ' geo.configScale_isEquivalentToCoordinateNorm c' (T β) _ (hT β)
  have hn := hasSmoothExtensionsInto_pathBlockSqNorms 𝒟 E hLA hLA2 𝒮.configScale σ' T hT hTl w hw0 fun t => (hw1 l2 t).1
  have hQa : ∀ f β, 𝒮.configScale.IsTameBilinear 𝒮.configScale 𝒮.equationScale (Q f β) := fun f β =>
    hCB X 𝒜 _ B.configCocycle hX _ B.configCocycle hX _ B.equationCocycle hY 𝒮.configScale 𝒮.configScale 𝒮.equationScale geo.configScale_isEquivalentToCoordinateNorm geo.configScale_isEquivalentToCoordinateNorm geo.equationScale_isEquivalentToCoordinateNorm (Q f β)
      ⟨fun _ _ => quadraticTermBilinear P (E.blockProjection β) f, fun _ => contDiffOn_const, hQ f β⟩
  exact ⟨⟨extendsSmoothly_weightedPerturbation 𝒟 E hLA hLA2 hE 𝒮.configScale 𝒮.equationScale Q hQa hn, hasSmoothExtensionsInto_pathConstraints 𝒟 E hE 𝒮.configScale hn,
    weightedPerturbation_equivariant_pathConstraints_invariant E hM hTE Fact.out hP hE geo hY Q hQ⟩, fun t u => perturbedEquation_eq_zero_iff_isSolution E hM Fact.out hP hE geo hY Q hQ t u⟩

instance instFactGeometricEquationsConsistent
    [Fact LocalOperatorsExist] [Fact FieldEquationTransitionCovariance] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds]
    [Fact CoordinateScaleBilinearBounds] [Fact SmoothLiftCalculus] [Fact SmoothExtensionClosedUnderOperations] [Fact VolumeDensityRatioWeight] [Fact GeometricSystemCorrespondence] : Fact ExtendedEquationZeroIffSolution :=
  ⟨geometricExtensionConditions_hold⟩
end MonopoleEquations
