import MonopoleEquations.SectionSpacesAndFibreAlgebras.KernelOperatorFormulas
import MonopoleEquations.SectionSpacesAndFibreAlgebras.KernelOperatorPerturbationDeriv
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
open KernelOperatorDerivative

theorem geometricThickening_localFormulas [Fact LocalOperatorsExist] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] [Fact VolumeDensityRatioWeight] [Fact ExistsWordValueLift]
    [Fact WordValueDerivGaugeCovariant] [Fact ContinuousExtensionProperties] [Fact CoordinateScaleDifferentialBounds] [Fact ExistsCoordinateScale] [Fact HasAssociatedBundleCocycles] [Fact DeformationOperatorGlobalProperties] : GeometricThickeningFormulas := by
  intro X _ _ _ _ _ _ _ 𝒜 r s V _ _ _ P hP B 𝒟 𝒮 h𝒮 p hp Θ hΘ t u
  exact ⟨kernelOperator_eq_zero_iff 𝒟 hΘ t u, thickeningInner_eq_extendedInner 𝒟 hP hΘ t, fun ξ a x hx => perturbation_apply 𝒟 hΘ t u ξ a x hx,
    hasDirectionalDeriv_perturbation_kernelOperator 𝒟 hP 𝒮 h𝒮 hp hΘ t u, fun a x hx ξ => kernelOperator_apply 𝒟 hΘ t u a x hx ξ,
    fun g w hw ψ a x hx => negativeAction_apply 𝒟 hP hΘ g w hw ψ a x hx⟩

instance instFactGeometricThickeningDictionary
    [Fact LocalOperatorsExist] [Fact FibreAlgebraOperationsContinuousLinear] [Fact BundleCocyclesOrthogonal] [Fact VolumeDensityRatioWeight] [Fact ExistsWordValueLift] [Fact WordValueDerivGaugeCovariant]
    [Fact ContinuousExtensionProperties] [Fact CoordinateScaleDifferentialBounds] [Fact ExistsCoordinateScale] [Fact HasAssociatedBundleCocycles] [Fact DeformationOperatorGlobalProperties] : Fact GeometricThickeningFormulas :=
  ⟨geometricThickening_localFormulas⟩

end MonopoleEquations
