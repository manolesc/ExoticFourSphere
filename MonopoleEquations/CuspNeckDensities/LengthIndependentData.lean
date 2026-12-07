import MonopoleEquations.CuspNeckDensities.NeckRescalingAndLattice
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.BubbleGluing

structure LengthIndependentData where
  constants : ConstantChoice
  twists : TwistFunctions
  profile : ℝ → ℝ
  profileInv : ℝ → ℝ
  cutoff : ℝ → ℝ
  transition : ℝ → ℝ
  smoothing : ℝ → ℝ
  baseModulus : ℝ
  sliceParam : ℝ
  massConst : ℝ
  baseBound : ℝ

def puncturePos (l : ℝ) : ℝ := (twoArtanhHalf ((Real.exp (-(2 * l)) / 2 : ℝ) : ℂ)).re
def scaleOfModulus (c : ConstantChoice) (l : ℝ) : ℝ := (2 * l + 2 * c.lengthOffset)⁻¹
def twistCoordOfLog (l : ℝ) (W : ℂ) : ℂ := twistCoordinate (Real.exp (2 * l) * localCoordAtOne (exp W))
def cuspDepth (c : ConstantChoice) (l : ℝ) (W : ℂ) : ℝ :=
  if ‖latticeReduce l W‖ < 1 / 2 then c.triangularEndDepthSum .horizontalNeg (conj (twistCoordOfLog l (latticeReduce l W))) else 0
def basePotentialNeck (c : ConstantChoice) (t t' : ℝ) (w : ℂ) : ℝ := c.basePotential t .horizontalNeg w +
  (selfInteractionTerm c.lengthOffset t' (c.neighbourDepth .horizontalNeg 2 w) + farInteractionTerm c.lengthOffset t' (c.neighbourDepth .horizontalNeg 2 w) - selfInteractionTerm c.lengthOffset t (c.neighbourDepth .horizontalNeg 2 w) - farInteractionTerm c.lengthOffset t (c.neighbourDepth .horizontalNeg 2 w))
def OnBubbleSide (l : ℝ) (W : ℂ) : Prop := ‖latticeReduce l W‖ < 1 / 2 ∧ ‖localCoordAtOne (exp (latticeReduce l W))‖ < Real.exp (-l)
def initialDensity (c : ConstantChoice) (l t : ℝ) (W : ℂ) : ℝ :=
  open Classical in if OnBubbleSide l W then
    basePotentialNeck c t (scaleOfModulus c l) (conj (twistCoordOfLog l (latticeReduce l W))) + 2 * logNorm (deriv (twistCoordOfLog l) (latticeReduce l W))
  else c.basePotential (scaleOfModulus c l) .horizontalDeck (exp (latticeReduce l W)) + 2 * (latticeReduce l W).re
def cuspDensity (c : ConstantChoice) (l t : ℝ) (W : ℂ) : ℝ :=
  selfInteractionTerm c.lengthOffset t (c.triangularEndDepthSum .horizontalNeg (conj (twistCoordOfLog l W))) + 2 * logNorm (deriv (twistCoordOfLog l) W / twistCoordOfLog l W)
def offPunctures (l : ℝ) : Set ℂ := {W | latticeReduce l W ≠ puncturePos l ∧ latticeReduce l W ≠ -puncturePos l}

namespace LengthIndependentData
variable (P : LengthIndependentData)
def basePuncture : ℝ := puncturePos P.baseModulus
def halfBaseModulus : ℝ := P.baseModulus / 2
def bumpRadius : ℝ := P.baseModulus + 10
def cuspDepthThreshold : ℝ := P.constants.terminalDepth + 10
def rampedModulus (τ : ℝ) : ℝ := P.baseModulus * Real.exp (P.cutoff (-τ - 1))
def modulusChange (l l' : ℝ) : ℂ → ℂ := stripNeckRescale P.profile P.profileInv l l' ∘ latticeTransplant l (radialNeckMap P.profile P.profileInv l l')
def twistedCoordinate (l a : ℝ) : ℂ → ℂ := latticeTransplant l (scaledBubbleTwist P.twists.radialTwist l a) ∘ P.modulusChange P.baseModulus l
def shearedCoordinate (l σ : ℝ) : ℂ → ℂ := horizontalShear P.twists.angularTwist (σ * l / 2) ∘ P.twistedCoordinate l (1 - σ)
def collarStretch (b B : ℝ) (z : ℂ) : ℂ := periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam b B z.re + z.im * I
def deformedCoordinate (τ B : ℝ) : ℂ → ℂ := P.collarStretch (smoothStep (τ - 4)) B ∘ P.shearedCoordinate (P.rampedModulus τ) (smoothStep (τ - 2))
def rotationAngle (τ : ℝ) : ℝ := 4 * π / 3 * smoothStep (τ - 5)
def complexCoordinate (τ B : ℝ) (x : ℂ) : ℂ :=
  P.deformedCoordinate τ B x + (rotationAngle τ * (1 - quasiPeriodicStep P.basePuncture P.halfBaseModulus (P.shearedCoordinate (P.rampedModulus τ) (smoothStep (τ - 2)) x).re) : ℝ) * I
def periodLatticePoint (τ B : ℝ) (j k : ℤ) : ℂ := j * P.rampedModulus τ + k * (smoothStep (τ - 2) * P.rampedModulus τ / 2 + 2 * π * I) +
  (2 * j + k) * (smoothStep (τ - 4) * B - rotationAngle τ * I)
def cuspDepthOfData (x : ℂ) : ℝ := cuspDepth P.constants P.baseModulus x
def deformedCoordinateAtBaseModulus (τ B : ℝ) : ℂ → ℂ := P.collarStretch (smoothStep (τ - 4)) B ∘ P.shearedCoordinate P.baseModulus (smoothStep (τ - 2))
def firstPeriod (τ B : ℝ) : ℂ := (P.baseModulus + 2 * smoothStep (τ - 4) * B : ℝ)
def secondPeriod (τ B : ℝ) : ℂ := (smoothStep (τ - 2) * P.baseModulus / 2 + smoothStep (τ - 4) * B : ℝ) + 2 * π * I
def polePosition (τ B : ℝ) : ℂ := (P.basePuncture + smoothStep (τ - 4) * B / 2 : ℝ)
def neckPeriod (τ B : ℝ) : ℝ := P.halfBaseModulus + smoothStep (τ - 4) * B
def latticeNeckDensity (τ B : ℝ) (X : ℂ) : ℝ := latticeBumpSum P.transition P.bumpRadius (P.firstPeriod τ B) (P.secondPeriod τ B) (P.polePosition τ B) X +
  smoothStep (τ - 3) * periodicCosecantProfile P.smoothing P.sliceParam (P.neckPeriod τ B) (X.re - P.neckPeriod τ B / 2) + P.massConst
def cuspMaxDensity (t τ B : ℝ) (x : ℂ) : ℝ :=
  if P.cuspDepthThreshold < P.cuspDepthOfData x then
    regularizedMax P.cutoff (cuspDensity P.constants P.baseModulus t (latticeReduce P.baseModulus (P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) x))) (P.latticeNeckDensity τ B (P.deformedCoordinateAtBaseModulus τ B x))
  else P.latticeNeckDensity τ B (P.deformedCoordinateAtBaseModulus τ B x)
def density (t τ B : ℝ) (x : ℂ) : ℝ :=
  (1 - smoothStep (τ - 1)) * initialDensity P.constants (P.rampedModulus τ) t (P.twistedCoordinate (P.rampedModulus τ) 1 x) + smoothStep (τ - 1) * P.cuspMaxDensity t τ B x
def fibreFactorHorizontalDeck (l : ℝ) (j : ℤ) (x : ℂ) : ℂ :=
  (Real.exp (rampedDepthCorrection P.constants.initialDepth .horizontalDeck (exp (P.twistedCoordinate l 1 x - j * l))) : ℝ) *
    exp (-π * P.twists.areaTwist (x.re / P.baseModulus - j) * I) * (unitVector (cutoffOneSubAtThreePoints (exp (P.twistedCoordinate l 1 x - j * l))))⁻¹
def fibreFactorHorizontalNeg (j k : ℤ) (x : ℂ) : ℂ :=
  let v := twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k)
  (Real.exp (rampedDepthCorrection P.constants.initialDepth .horizontalNeg v) : ℝ) * conj (unitVector (cutoffOneSubAtThreePoints (conj v)⁻¹)) * exp ((P.twists.radialTwist (logNorm v) / 2 : ℝ) * I)
def logDerivative (E : ℂ → ℂ) (x : ℂ) : ℂ →L[ℝ] ℂ := (E x)⁻¹ • fderiv ℝ E x
def latticePhaseForm (l : ℝ) (x : ℂ) : ℂ →L[ℝ] ℂ :=
  open Classical in
  (if OnBubbleSide P.baseModulus x then logDerivative (P.fibreFactorHorizontalNeg (realLatticeIndex P.baseModulus x) (imagLatticeIndex x)) x else logDerivative (P.fibreFactorHorizontalDeck l (realLatticeIndex P.baseModulus x)) x) -
    (realLatticeIndex P.baseModulus x : ℂ) • fderiv ℝ (P.twistedCoordinate l 1) x
def phaseForm (τ : ℝ) (x : ℂ) : ℂ →L[ℝ] ℂ := (1 - smoothStep τ) • P.latticePhaseForm (P.rampedModulus τ) x +
  smoothStep τ • fderiv ℝ (fun y => ((-(P.cuspDepthOfData y) / 2 : ℝ) : ℂ)) x
def fibreData (t τ B : ℝ) : HolomorphicFibreData := ⟨P.complexCoordinate τ B, P.density t τ B, P.phaseForm τ⟩
def reflection (x : ℂ) : ℂ := -conj x - (P.baseModulus * P.twists.angularTwist x.im : ℝ)
def collarLength (B : ℝ) : ℝ := P.halfBaseModulus + B + 2 * P.sliceParam
def collarMargin : ℝ := P.baseModulus / 4 + 2 * P.sliceParam + P.bumpRadius + 2

structure IsAdmissible : Prop where
  isNeckCoordinate : IsNeckCoordinate P.profile P.profileInv
  isSmoothPositivePart : IsSmoothPositivePart P.cutoff
  isSmoothConvexRamp : IsSmoothConvexRamp P.transition
  isSmoothAbs : IsSmoothAbs P.smoothing
  twenty_le_initialDepth : 20 ≤ P.constants.initialDepth
  one_le_lengthOffset : 1 ≤ P.constants.lengthOffset
  initialDepth_add_two_le_terminalDepth : P.constants.initialDepth + 2 ≤ P.constants.terminalDepth
  hundred_mul_terminalDepth_add_lengthOffset_le : 100 * (P.constants.terminalDepth + P.constants.lengthOffset) ≤ P.baseModulus
  one_le_neckShift : 1 ≤ P.sliceParam
  ten_mul_radius_le_stretchThreshold : 10 * P.bumpRadius ≤ P.baseBound
  isSmoothDiffeoFamily_collarStretch : IsSmoothDiffeoFamily {p : ℝ × ℝ | P.baseBound - 1 < p.2} (fun p => periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam (smoothStep p.1) p.2) ∧
    ∀ b B, 0 ≤ b → b ≤ 1 → P.baseBound - 1 < B → ∀ u, 0 < deriv (periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam b B) u
  arctanSinh_estimate_of_threshold_le : ∀ B, P.baseBound ≤ B → TubeModelGeometry.arctanSinh 12 * P.collarLength B / π ≤ P.collarLength B / 2 - P.collarMargin ∧ 200 * π ≤ P.collarLength B
end LengthIndependentData

def sequentialChoiceFilter (c : ConstantChoice) (tw : TwistFunctions) (G Gi ρ ψ sm : ℝ → ℝ) : Filter LengthIndependentData :=
  atTop.bind fun l0 => atTop.bind fun ss => atTop.bind fun Mc => atTop.map fun B0 =>
    (⟨c, tw, G, Gi, ρ, ψ, sm, l0, ss, Mc, B0⟩ : LengthIndependentData)
def EventuallyInChoiceOrder (Q : LengthIndependentData → Prop) : Prop := ∀ᶠ c in constantChoiceFilter, ∀ tw G Gi ρ ψ sm, IsNeckCoordinate G Gi → IsSmoothPositivePart ρ → IsSmoothConvexRamp ψ → IsSmoothAbs sm →
  ∀ᶠ P in sequentialChoiceFilter c tw G Gi ρ ψ sm, Q P
theorem EventuallyInChoiceOrder.and {Q Q' : LengthIndependentData → Prop} (h : EventuallyInChoiceOrder Q) (h' : EventuallyInChoiceOrder Q') : EventuallyInChoiceOrder fun P => Q P ∧ Q' P := by
  filter_upwards [h, h'] with c h h' tw G Gi ρ ψ sm a b d e
  exact (h tw G Gi ρ ψ sm a b d e).and (h' tw G Gi ρ ψ sm a b d e)
theorem EventuallyInChoiceOrder.mono {Q Q' : LengthIndependentData → Prop} (h : EventuallyInChoiceOrder Q) (H : ∀ P, Q P → Q' P) : EventuallyInChoiceOrder Q' := by
  filter_upwards [h] with c h tw G Gi ρ ψ sm a b d e
  exact (h tw G Gi ρ ψ sm a b d e).mono H
theorem eventually_sequentialChoiceFilter_iff {c tw G Gi ρ ψ sm} {Q : LengthIndependentData → Prop} : (∀ᶠ P in sequentialChoiceFilter c tw G Gi ρ ψ sm, Q P) ↔
    ∀ᶠ l0 in atTop, ∀ᶠ ss in atTop, ∀ᶠ Mc in atTop, ∀ᶠ B0 in atTop,
      Q ⟨c, tw, G, Gi, ρ, ψ, sm, l0, ss, Mc, B0⟩ := by
  simp only [sequentialChoiceFilter, eventually_bind, eventually_map]

def EventuallyQualitativeConditions : Prop := EventuallyInChoiceOrder LengthIndependentData.IsAdmissible

end MonopoleEquations.SurfaceDegenerationHypotheses
