import MonopoleEquations.TimeFunctionCharts.EndpointChartInjectivity
open scoped ContDiff Topology Real ComplexConjugate
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

theorem endpointCoordsImplyEndpointChart_holds [Fact LargeParametersForAdmissible] [Fact GeometricPropertiesForAdmissible] [Fact SchedulePropertiesHold] [Fact RadiusCutoffStripFormulaForAdmissible] [Fact CutoffFunctionProperties] [Fact ArctanSinhProperties]
    [Fact TubeModelGeometry.ArgumentFormProperties] : EndpointCoordsImplyEndpointChart := by
  have h := ((Fact.out : LargeParametersForAdmissible).and_const (Fact.out : GeometricPropertiesForAdmissible)).and_const ((Fact.out : SchedulePropertiesHold).and_const (Fact.out : RadiusCutoffStripFormulaForAdmissible))
  refine HoldsForAdmissibleData.mono h fun a _ C₁ _ ok hh => ?_
  obtain ⟨⟨⟨C₂, hB⟩, hG⟩, hS, hSt⟩ := hh
  intro ψ h1
  exact EndpointChartDeckInjectivity.isEndpointChart (C₁ := C₁)
    ⟨ok, hB.2.2.2.2.2.1, hB.2.2.2.1, hB.2.2.1, hS, hG, hSt, Fact.out, Fact.out, Fact.out, h1⟩

instance instFactEndpointCoordsImplyEndpointChart [Fact LargeParametersForAdmissible] [Fact GeometricPropertiesForAdmissible]
    [Fact SchedulePropertiesHold] [Fact RadiusCutoffStripFormulaForAdmissible] [Fact CutoffFunctionProperties] [Fact ArctanSinhProperties]
    [Fact TubeModelGeometry.ArgumentFormProperties] : Fact EndpointCoordsImplyEndpointChart := ⟨endpointCoordsImplyEndpointChart_holds⟩

end MonopoleEquations.BubbleGluing
