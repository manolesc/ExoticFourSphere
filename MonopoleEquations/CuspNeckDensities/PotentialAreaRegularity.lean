import MonopoleEquations.CuspNeckDensities.InitialDensitySmoothness

open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.BubbleGluing

noncomputable section

namespace MonopoleEquations.SurfaceDegenerationHypotheses

theorem potentialAreaRegularOfAdmissible_of_properties [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact ProfileFunctionProperties] : PotentialAreaRegularOfAdmissible := fun P hP =>
  { contDiffOn_initialDensity := MonopoleEquations.PeriodicInitialDensity.contDiffOn_initialDensity P hP
    isOpen_initialDensity_domain := MonopoleEquations.PeriodicInitialDensity.isOpen_initialDensityDomain P hP
    initialDensity_add_latticePoint := MonopoleEquations.PeriodicInitialDensity.initialDensity_add_latticePoint_of_half_lt P hP
    initialDensity_eq_basePotential_add_two_mul_re := MonopoleEquations.PeriodicInitialDensity.initialDensity_eq_basePotential_horizontalDeck P hP
    initialDensity_eq_basePotentialNeck_of_near_zero := MonopoleEquations.PeriodicInitialDensity.initialDensity_eq_basePotentialNeck P hP
    lt_neg_logNorm_or_eq_zero_of_near_zero := MonopoleEquations.PeriodicInitialDensity.half_lt_neg_logNorm_or_eq_zero P hP
    initialDensity_eq_neckProfile_of_re := MonopoleEquations.PeriodicInitialDensity.initialDensity_eq_neckProfile P hP
    initialDensity_eq_neckProfile_of_near_zero := MonopoleEquations.PeriodicInitialDensity.initialDensity_eq_of_mem_neck P hP
    initialDensity_eq_cuspDensity_of_deep := MonopoleEquations.PeriodicInitialDensity.initialDensity_eq_cuspDensity_latticeReduce P hP }

instance instFactPotentialAreaRegularOfAdmissible [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact ProfileFunctionProperties] :
    Fact PotentialAreaRegularOfAdmissible := ⟨potentialAreaRegularOfAdmissible_of_properties⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
