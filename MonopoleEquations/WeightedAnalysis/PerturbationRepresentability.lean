import MonopoleEquations.WeightedAnalysis.PerturbationSeparation
open scoped Quaternion Topology RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem concreteRealization_perturbation [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact MultilinearMapLifts] [Fact SmoothLiftCalculus] [Fact RealizationFieldEquationFormulas]
    [Fact FieldComponentProperties] [Fact FrameChangeActionProperties] [Fact StandardScaleOperatorBounds] [Fact ScaledJetPointwiseBound] [Fact CutoffProperties] : PerturbationRepresentable := by
  intro D hD 𝒮 h𝒮 R₁ R₂ e hR he
  obtain ⟨N, hN, hNl⟩ := PolynomialPerturbation.exists_nonlinearOperator_extendsSmoothly D hD 𝒮 h𝒮 hR he
  obtain ⟨DN, hDN⟩ := PolynomialPerturbation.exists_linearizedOperator D hD 𝒮 h𝒮 hR he
  have hrep : D.RepresentsPerturbation e N DN := ⟨hN, hDN⟩
  exact ⟨N, DN, hrep, ⟨hNl, PolynomialPerturbation.apply_gaugeAct_eq_of_representsPerturbation D hD 𝒮 h𝒮 he N DN hrep,
    PolynomialPerturbation.exists_separating_hasDerivAt_of_representsPerturbation D 𝒮 h𝒮 e N DN hrep⟩⟩

instance instFactPerturbationRepresentable
    [Fact ScaleFunctionsProperties] [Fact ScaledDerivBoundedCalculus] [Fact WeightProperties] [Fact MultilinearMapLifts] [Fact SmoothLiftCalculus] [Fact RealizationFieldEquationFormulas]
    [Fact FieldComponentProperties] [Fact FrameChangeActionProperties] [Fact StandardScaleOperatorBounds] [Fact ScaledJetPointwiseBound] [Fact CutoffProperties] : Fact PerturbationRepresentable := ⟨concreteRealization_perturbation⟩
end MonopoleEquations
