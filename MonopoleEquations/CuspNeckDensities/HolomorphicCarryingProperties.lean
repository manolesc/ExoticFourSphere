import MonopoleEquations.CuspNeckDensities.HolomorphicCarryingSymm
open scoped ContDiff Topology
open Filter Set FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses

theorem carriesHolomorphicallySpec : CarriesHolomorphicallySpec where
  trans := MonopoleEquations.HolomorphicCarrying.carriesHolomorphicallyAt_trans
  carriesHolomorphicallyAt_congr := MonopoleEquations.HolomorphicCarrying.carriesHolomorphicallyAt_congr
  pullback_right_iff := MonopoleEquations.HolomorphicCarrying.carriesHolomorphicallyAt_pullback_right_iff
  pullback_left := MonopoleEquations.HolomorphicCarrying.carriesHolomorphicallyAt_pullback_left
  carriesHolomorphicallyAt_symm := MonopoleEquations.HolomorphicCarrying.carriesHolomorphicallyAt_symm
  traceIteratedFDeriv_eq_traceSecondDeriv := fun u z => congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane u) z

instance instFactCarriesFrameFunctionProperties : Fact CarriesHolomorphicallySpec := ⟨carriesHolomorphicallySpec⟩

theorem eventuallyStandard [Fact EventuallyQualitativeConditions] [Fact ModulusTransitionPropertiesHold] [Fact CoordinateRegularityHolds] [Fact CuspDepthPropertiesHold] [Fact PotentialAreaRegularOfAdmissible] [Fact EventuallyPotentialSmooth] [Fact AngleRegularOfPotentialRegular]
    [Fact EventuallyPotentialAreaPos] [Fact EventuallyPotentialGradientPos] [Fact EventuallyPotentialPos] : EventuallyStandard := by
  have h := EventuallyInChoiceOrder.and (EventuallyInChoiceOrder.and (EventuallyInChoiceOrder.and (EventuallyInChoiceOrder.and (Fact.out : EventuallyQualitativeConditions) (Fact.out : EventuallyPotentialSmooth)) (Fact.out : EventuallyPotentialAreaPos))
    (Fact.out : EventuallyPotentialGradientPos)) (Fact.out : EventuallyPotentialPos)
  exact EventuallyInChoiceOrder.mono h fun P ⟨⟨⟨⟨ok, u⟩, uap⟩, ugp⟩, up⟩ =>
    ⟨ok, (Fact.out : ModulusTransitionPropertiesHold) P ok, (Fact.out : CoordinateRegularityHolds) P ok, (Fact.out : CuspDepthPropertiesHold) P ok, (Fact.out : PotentialAreaRegularOfAdmissible) P ok, u,
      (Fact.out : AngleRegularOfPotentialRegular) P ok u, uap, ugp, up⟩

instance instFactStandardEigenvalueBounds
    [Fact EventuallyQualitativeConditions] [Fact ModulusTransitionPropertiesHold] [Fact CoordinateRegularityHolds] [Fact CuspDepthPropertiesHold] [Fact PotentialAreaRegularOfAdmissible] [Fact EventuallyPotentialSmooth] [Fact AngleRegularOfPotentialRegular]
    [Fact EventuallyPotentialAreaPos] [Fact EventuallyPotentialGradientPos] [Fact EventuallyPotentialPos] : Fact EventuallyStandard := ⟨eventuallyStandard⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
