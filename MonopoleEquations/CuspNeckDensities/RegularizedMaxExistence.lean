import MonopoleEquations.CuspNeckDensities.SmoothRampAndAbsConstruction
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses

theorem regularizedMaxSecondDerivSumGeMin [Fact TraceSecondDerivRules] : RegularizedMaxSecondDerivSumGeMin := by
  refine ⟨⟨RegularizedMaxConstruction.transitionIntegral, RegularizedMaxConstruction.isSmoothPositivePart_transitionIntegral⟩, ?_⟩
  intro ρ hρ u v z hu hv
  exact RegularizedMaxConstruction.isSmoothNear_regularizedMax_and_min_le_traceSecondDeriv Fact.out hρ hu hv

instance instFactRegularizedMaxSecondDerivSumGeMin [Fact TraceSecondDerivRules] : Fact RegularizedMaxSecondDerivSumGeMin := ⟨regularizedMaxSecondDerivSumGeMin⟩

theorem exists_smoothConvexRamp : ExistsSmoothConvexRamp := ⟨_, RegularizedMaxConstruction.isSmoothConvexRamp_integralExpNegInv⟩

instance instFactExistsSmoothConvexRamp : Fact ExistsSmoothConvexRamp := ⟨exists_smoothConvexRamp⟩

theorem exists_smoothAbs : ExistsSmoothAbs := ⟨_, RegularizedMaxConstruction.isSmoothAbs_twoTransitionIntegralSub⟩

instance instFactExistsSmoothAbs : Fact ExistsSmoothAbs := ⟨exists_smoothAbs⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
