import MonopoleEquations.AreaEstimates.NeckInitialAreaBound

noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses

theorem neckAreaEstimates [Fact MonopoleEquations.BubbleGluing.ProfileFunctionProperties] [Fact MonopoleEquations.LIntegralProductFormulas] [Fact TwoArtanhHalfProperties] : NeckAreaEstimates := fun _ hs =>
  ⟨NeckAreaBound.initialAreaBoundFarRe_of_standardHypotheses Fact.out Fact.out hs, NeckAreaBound.initialAreaBoundNeck_of_standardHypotheses Fact.out Fact.out Fact.out hs⟩

instance instFactNeckAreaEstimates [Fact MonopoleEquations.BubbleGluing.ProfileFunctionProperties] [Fact MonopoleEquations.LIntegralProductFormulas] [Fact TwoArtanhHalfProperties] :
    Fact NeckAreaEstimates := ⟨neckAreaEstimates⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
