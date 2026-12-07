import MonopoleEquations.CuspNeckDensities.ThickScaleParametrization
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.ThickPuncturedDiscCharts

variable (P : LengthIndependentData) (b : ℝ)

def logRadiusBound : ℝ := max b (P.constants.initialDepth + 1) / 2 + 1

def compactCentreSet : Set ℂ := {y | Real.exp (-logRadiusBound P b) ≤ ‖y‖ ∧ ‖y‖ ≤ Real.exp (logRadiusBound P b) ∧
  Real.exp (-P.thickRadius) * ‖y + 1‖ ≤ 2 * ‖y - 1‖}

def openCentreNhd : Set ℂ := {y | Real.exp (-(logRadiusBound P b + 1)) < ‖y‖ ∧ ‖y‖ < Real.exp (logRadiusBound P b + 1) ∧
  Real.exp (-(P.thickRadius + 1)) * ‖y + 1‖ < 2 * ‖y - 1‖}

def compactParamSet : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ scaleOfModulus P.constants P.baseModulus ∧ p.1 * (P.constants.lengthOffset + b + 1) ≤ 1 / 2 ∧
  0 ≤ p.2 ∧ p.2 ≤ scaleOfModulus P.constants P.baseModulus}

def openParamNhd : Set (ℝ × ℝ) := {p | |p.1| < 2 * scaleOfModulus P.constants P.baseModulus ∧ |p.1| * (P.constants.lengthOffset + b + 1) < 3 / 4 ∧
  |p.2| < 2 * scaleOfModulus P.constants P.baseModulus}

def compactDomain : Set ((ℝ × ℝ) × ℂ) := compactParamSet P b ×ˢ compactCentreSet P b

def openDomain : Set ((ℝ × ℝ) × ℂ) := openParamNhd P b ×ˢ openCentreNhd P b

def basePotentialConj (c : ConstantChoice) (q : (ℝ × ℝ) × ℂ) : ℝ := basePotentialNeck c q.1.1 q.1.2 (conj q.2)

def endDepthSumConj (c : ConstantChoice) (y : ℂ) : ℝ := c.triangularEndDepthSum .horizontalNeg (conj y)

def puncturedDisc (l : ℝ) : Set ℂ := {W | ‖W‖ < 2 ∧ W ≠ -puncturePos l}

def twistCoordInv (l : ℝ) : ℂ → ℂ := Function.invFunOn (twistCoordOfLog l) (puncturedDisc l)

def untwistedLogCoord (y : ℂ) : ℂ := twistCoordInv P.baseModulus (P.radialTwistMap (-1) y)

def fibreFactorOfCentre (y : ℂ) : ℂ := P.fibreFactorHorizontalNeg 0 0 (untwistedLogCoord P y)

def logShiftedDepthSum (q : (ℝ × ℝ) × ℂ) : ℝ := Real.log (P.constants.lengthOffset + endDepthSumConj P.constants q.2)

def chartParameters (q : (ℝ × ℝ) × ℂ) : ℝ × ℝ × ℝ × ℝ :=
  (basePotentialConj P.constants q, Real.log ‖fibreFactorOfCentre P q.2‖, endDepthSumConj P.constants q.2, logShiftedDepthSum P q)

end MonopoleEquations.ThickPuncturedDiscCharts
