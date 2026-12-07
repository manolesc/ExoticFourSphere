import MonopoleEquations.CuspNeckDensities.EndRegionNeckCharts
import MonopoleEquations.CuspNeckDensities.EndRegionThickCharts
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.EndRegionCharts

theorem endNeckConditionHolds_proof [Fact SmoothDiffeoFamilyClosure] [Fact TraceSecondDerivRules] [Fact CarriesHolomorphicallySpec] [Fact TwoLogCosecantProfileProperties] [Fact UniformDerivBoundsClosedUnderAlgebra]
    [Fact UniformDerivBoundsClosedUnderComp] : EndNeckConditionHolds :=
  fun P hP => hasEndNeckCharts P hP

instance instFactEndNeckConditionHolds
    [Fact SmoothDiffeoFamilyClosure] [Fact TraceSecondDerivRules] [Fact CarriesHolomorphicallySpec] [Fact TwoLogCosecantProfileProperties] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp] :
    Fact EndNeckConditionHolds := ⟨endNeckConditionHolds_proof⟩

theorem endThickConditionOfLocalized_holds [Fact SmoothDiffeoFamilyClosure] [Fact TraceSecondDerivRules] [Fact CarriesHolomorphicallySpec] [Fact UniformRescaledDiscBounds] [Fact UniformDerivBoundsClosedUnderAlgebra]
    [Fact UniformDerivBoundsClosedUnderComp] [Fact UniformDerivBoundsSpecialFunctions] : EndThickConditionOfLocalized :=
  fun P hP hE => hasEndThickCharts P hP hE

instance instFactEndThickConditionOfLocalized
    [Fact SmoothDiffeoFamilyClosure] [Fact TraceSecondDerivRules] [Fact CarriesHolomorphicallySpec] [Fact UniformRescaledDiscBounds] [Fact UniformDerivBoundsClosedUnderAlgebra] [Fact UniformDerivBoundsClosedUnderComp]
    [Fact UniformDerivBoundsSpecialFunctions] : Fact EndThickConditionOfLocalized := ⟨endThickConditionOfLocalized_holds⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
