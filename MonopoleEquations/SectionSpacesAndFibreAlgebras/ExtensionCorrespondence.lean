import MonopoleEquations.SectionSpacesAndFibreAlgebras.ExtendedConfigurationTransversality
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
open ExtendedConfigurationCorrespondence

theorem geometricExtensionCorrespondence [Fact GeometricSystemCorrespondence] [Fact GeometricThickeningFormulas] [Fact LocalOperatorsExist] [Fact BundleCocyclesOrthogonal] [Fact IntegralPropertiesHold]
    [Fact HasAssociatedBundleCocycles] : ThickenedZeroIffSolution := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 𝒮 h𝒮 p hp hx Θ hΘ σ κ hσ t u ξ
  have hGD : GeometricSystemCorrespondence := Fact.out
  have hGT : GeometricThickeningFormulas := Fact.out
  exact ⟨isExtendedZero_iff_isSolution 𝒟 hGD hGT hP 𝒮 h𝒮 hp hΘ hσ t u ξ,
    fun hz hon => transverse_of_zero_of_surjective 𝒟 hGD hGT (Fact.out (p := LocalOperatorsExist)) (Fact.out (p := BundleCocyclesOrthogonal))
      (Fact.out (p := IntegralPropertiesHold)) (Fact.out (p := HasAssociatedBundleCocycles)) hP 𝒮 h𝒮 hp hx hΘ hσ t u ξ hz hon,
    fun k χ hχ => isFrame_toExtendedFamily_of_frame 𝒟 hGT hP 𝒮 h𝒮 hp hΘ t u k χ hχ⟩

instance instFactThickenedZeroIffSolution
    [Fact GeometricSystemCorrespondence] [Fact GeometricThickeningFormulas] [Fact LocalOperatorsExist] [Fact BundleCocyclesOrthogonal] [Fact IntegralPropertiesHold] [Fact HasAssociatedBundleCocycles] :
    Fact ThickenedZeroIffSolution := ⟨geometricExtensionCorrespondence⟩

end MonopoleEquations
