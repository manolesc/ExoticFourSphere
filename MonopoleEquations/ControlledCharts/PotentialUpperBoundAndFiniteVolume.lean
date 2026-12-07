import MonopoleEquations.ControlledCharts.PotentialUpperBoundProfileEstimates
import MonopoleEquations.ControlledCharts.FiniteBaseVolume

namespace MonopoleEquations.BubbleGluing

theorem potentialLeInitialAddConst [Fact ProfileFunctionProperties] [Fact TubeDepthProperties] [Fact DepthFunctionProperties] : PotentialLeInitialAddConst :=
  PotentialUpperBound.potentialLeInitialAddConst_of_properties (Fact.out : ProfileFunctionProperties) (Fact.out : TubeDepthProperties) (Fact.out : DepthFunctionProperties)

instance instFactPotentialLeInitialAddConst [Fact ProfileFunctionProperties] [Fact TubeDepthProperties] [Fact DepthFunctionProperties] :
    Fact PotentialLeInitialAddConst := ⟨potentialLeInitialAddConst⟩

theorem finiteBaseVolume [Fact DepthFunctionProperties] [Fact PotentialsSmooth] [Fact LIntegralProductFormulas] : FiniteBaseVolume :=
  PotentialUpperBound.finiteBaseVolume_of_properties (Fact.out : DepthFunctionProperties) (Fact.out : PotentialsSmooth) (Fact.out : LIntegralProductFormulas)

instance instFactFiniteBaseVolume [Fact DepthFunctionProperties] [Fact PotentialsSmooth]
    [Fact LIntegralProductFormulas] : Fact FiniteBaseVolume := ⟨finiteBaseVolume⟩

end MonopoleEquations.BubbleGluing
