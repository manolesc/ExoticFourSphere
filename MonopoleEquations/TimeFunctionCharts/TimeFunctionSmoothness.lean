import MonopoleEquations.TimeFunctionCharts.GeometricCutoffSmoothness
noncomputable section
namespace MonopoleEquations.BubbleGluing

theorem timeFunctionSmoothForAdmissible [Fact LargeParametersForAdmissible] [Fact GeometricPropertiesForAdmissible] [Fact CutoffFunctionProperties] [Fact RadiusCutoffStripFormulaForAdmissible] [Fact GeometricChartPropertiesHold] [Fact TubeModelGeometry.CutoffCoordinateBounds] :
    TimeFunctionSmoothForAdmissible := by
  have h1 : HoldsForAdmissibleData fun a _ => ∃ C₁, LargeParameters a C₁ := (Fact.out : LargeParametersForAdmissible)
  have h2 : HoldsForAdmissibleData fun a _ => GeometricProperties a := (Fact.out : GeometricPropertiesForAdmissible)
  have h3 : HoldsForAdmissibleData fun a _ => RadiusCutoffStripFormula a := (Fact.out : RadiusCutoffStripFormulaForAdmissible)
  have h4 : HoldsForAdmissibleData fun a _ => DepthMapProperties a := (Fact.out : GeometricChartPropertiesHold)
  have h := ((h1.and_const h2).and_const h3).and_const h4
  show HoldsForAdmissibleData fun a _ => TimeFunctionSmooth a
  exact HoldsForAdmissibleData.mono h fun a _ _ _ _ ⟨⟨⟨⟨_, hB⟩, hG⟩, hS⟩, hT⟩ =>
    TimeFunctionSmoothness.timeFunctionSmooth_of_largeParameters hB hG (Fact.out : CutoffFunctionProperties) hS hT (Fact.out : TubeModelGeometry.CutoffCoordinateBounds)

instance instFactTimeFunctionSmoothForAdmissible
    [Fact LargeParametersForAdmissible] [Fact GeometricPropertiesForAdmissible] [Fact CutoffFunctionProperties] [Fact RadiusCutoffStripFormulaForAdmissible] [Fact GeometricChartPropertiesHold] [Fact TubeModelGeometry.CutoffCoordinateBounds] :
    Fact TimeFunctionSmoothForAdmissible := ⟨timeFunctionSmoothForAdmissible⟩

end MonopoleEquations.BubbleGluing
