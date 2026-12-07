import MonopoleEquations.CuspNeckDensities.ThickPuncturedDiscChartData
import MonopoleEquations.AreaEstimates.CompactParameterSets
import MonopoleEquations.AreaEstimates.UntwistedLogCoord
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.ThickPuncturedDiscCharts

theorem untwistedLogCoord_spec (P : LengthIndependentData) (b : ℝ) (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) : ∀ y ∈ openCentreNhd P b,
    ‖untwistedLogCoord P y‖ < 1 / 400 ∧ untwistedLogCoord P y ∈ offPunctures P.baseModulus ∧ twistCoordOfLog P.baseModulus (untwistedLogCoord P y) = P.radialTwistMap (-1) y ∧ IsSmoothNear (untwistedLogCoord P) y ∧
    P.cuspDepthOfData (untwistedLogCoord P y) = endDepthSumConj P.constants y ∧ ‖localCoordAtOne (exp (untwistedLogCoord P y))‖ ≤ Real.exp (-(2 * P.baseModulus) + P.baseModulus / 2) :=
  MonopoleEquations.ConjugateBasePotentialPositivity.untwistedLogCoord_spec P b hs hpun hath

theorem injOn_untwistedLogCoord (P : LengthIndependentData) (b : ℝ) (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) :
    InjOn (untwistedLogCoord P) (openCentreNhd P b) :=
  MonopoleEquations.ConjugateBasePotentialPositivity.injOn_untwistedLogCoord P b hs hpun hath

theorem radialTwistMap_mem_compactCentreSet_and_untwistedLogCoord_eq (P : LengthIndependentData) (b : ℝ) (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) : ∀ x₀ ∈ offPunctures P.baseModulus, ‖x₀‖ < 1 →
    ‖localCoordAtOne (exp x₀)‖ ≤ Real.exp (-(2 * P.baseModulus) + P.thickRadius) → P.cuspDepthOfData x₀ ≤ b →
    P.radialTwistMap 1 (twistCoordOfLog P.baseModulus x₀) ∈ compactCentreSet P b ∧ untwistedLogCoord P (P.radialTwistMap 1 (twistCoordOfLog P.baseModulus x₀)) = x₀ :=
  MonopoleEquations.ConjugateBasePotentialPositivity.untwistedLogCoord_radialTwistMap_twistCoordOfLog P b hs hpun hath

theorem isCompact_compactDomain_and_isOpen_openDomain (P : LengthIndependentData) (b : ℝ) (hok : P.IsAdmissible) : IsCompact (compactDomain P b) ∧ IsOpen (openDomain P b) ∧ compactDomain P b ⊆ openDomain P b ∧
    compactCentreSet P b ⊆ openCentreNhd P b :=
  MonopoleEquations.ConjugateBasePotentialPositivity.isCompact_compactDomain_subset_openDomain P b hok

end MonopoleEquations.ThickPuncturedDiscCharts
