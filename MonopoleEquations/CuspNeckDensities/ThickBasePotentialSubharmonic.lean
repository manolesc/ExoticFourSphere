import MonopoleEquations.CuspNeckDensities.UntwistedLogCoordinate
import MonopoleEquations.AreaEstimates.BasePotentialPositivity
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.ThickPuncturedDiscCharts

def BasePotentialStrictlySubharmonic (c : ConstantChoice) : Prop := ∀ D (w : ℂ), w ≠ 0 → w ≠ 1 → 0 < Laplacian.laplacian (fun w : ℂ => c.basePotential 0 D w) w

theorem traceSecondDeriv_basePotentialConj_pos (P : LengthIndependentData) (b : ℝ) (hs : P.StandardHypotheses) (hbp : BasePotentialStrictlySubharmonic P.constants) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) (hprof : ProfileFunctionProperties)
    (hca : MonopoleEquations.SurfaceDegenerationHypotheses.CarriesHolomorphicallySpec) (hlap : TraceSecondDerivRules) : ∀ q ∈ compactDomain P b, 0 < traceSecondDeriv (fun y => basePotentialConj P.constants (q.1, y)) q.2 :=
  MonopoleEquations.ConjugateBasePotentialPositivity.traceSecondDeriv_basePotentialConj_pos P b hs hbp hpun hath hprof hca hlap

end MonopoleEquations.ThickPuncturedDiscCharts
