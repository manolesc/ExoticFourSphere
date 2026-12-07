import MonopoleEquations.CuspNeckDensities.UntwistedLogCoordinate
import MonopoleEquations.AreaEstimates.ConjugateBasePotentialSmoothness
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.ThickPuncturedDiscCharts

theorem contDiffOn_openDomain (P : LengthIndependentData) (b : ℝ) (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) (hprof : ProfileFunctionProperties) :
    ContDiffOn ℝ ∞ (basePotentialConj P.constants) (openDomain P b) ∧ ContDiffOn ℝ ∞ (chartParameters P) (openDomain P b) ∧ ContDiffOn ℝ ∞ (logShiftedDepthSum P) (openDomain P b) :=
  MonopoleEquations.ConjugateBasePotentialPositivity.contDiffOn_openDomain P b hs hpun hath hprof

theorem exists_radius_norm_fibreFactorOfCentre_div_sub_one_lt (P : LengthIndependentData) (b : ℝ) (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) (hprof : ProfileFunctionProperties) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ y₀ ∈ compactCentreSet P b, ∀ y, ‖y - y₀‖ < r₀ → ‖fibreFactorOfCentre P y / fibreFactorOfCentre P y₀ - 1‖ < 1 :=
  MonopoleEquations.ConjugateBasePotentialPositivity.exists_pos_norm_fibreFactorOfCentre_div_sub_one_lt P b hs hpun hath hprof

end MonopoleEquations.ThickPuncturedDiscCharts
