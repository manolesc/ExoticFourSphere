import MonopoleEquations.WeightedAnalysis.CovariantDerivativeDifference
noncomputable section
namespace MonopoleEquations
open ModelDeformationComplex ModelDeformationComplex.CouplingPath

theorem gaugeEquivariance [Fact RealizationFieldEquationFormulas] [Fact RealizationAlgebraicIdentities] [Fact GaugeActionCoordFormulas] [Fact LinearizationCoordFormulas] [Fact FieldComponentProperties] [Fact WeightProperties]
    [Fact InterpolatedMetricFamilyProperties] [Fact TipParallelSectionProperties] : PlanarGaugeEquivariance := fun _ hD _ h𝒮 =>
  ⟨FieldEquationGaugeEquivariance.gaugeAct_mul hD h𝒮, FieldEquationGaugeEquivariance.equation_gaugeAct hD h𝒮, FieldEquationGaugeEquivariance.linearization_gaugeAct hD h𝒮, FieldEquationGaugeEquivariance.infinitesimalAction_gaugeAct hD h𝒮,
    FieldEquationGaugeEquivariance.covariantDeriv_eq_sub hD h𝒮⟩

instance instFactGaugeEquivariance
    [Fact RealizationFieldEquationFormulas] [Fact RealizationAlgebraicIdentities] [Fact GaugeActionCoordFormulas] [Fact LinearizationCoordFormulas] [Fact FieldComponentProperties] [Fact WeightProperties]
    [Fact InterpolatedMetricFamilyProperties] [Fact TipParallelSectionProperties] : Fact PlanarGaugeEquivariance := ⟨gaugeEquivariance⟩

end MonopoleEquations
