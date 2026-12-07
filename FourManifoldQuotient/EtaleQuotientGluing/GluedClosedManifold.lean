import FourManifoldQuotient.EtaleQuotientGluing.TubeFaces

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient

def Parameters.circleNormalCoord (k : Parameters) (w : ℂ) : ℝ :=
  (1 - smoothCutoff (normSq (w - 1) / (‖w‖ * k.cutoffRadius ^ 2))) * logNorm w -
    smoothCutoff (normSq (w - 1) / (‖w‖ * k.cutoffRadius ^ 2)) * Real.arcsin (unitVector (-localCoordAtOne w)).re

def Parameters.shiftedLogRadius (k : Parameters) (w : ℂ) : ℝ := logNorm (localCoordAtOne w) + 2 * k.neckLength + Real.log k.cutoffRadius

def blendedEndProfile (lam θ ρ : ℝ) : ℝ :=
  (ρ * smoothCutoff (ρ - 1) + 3 * (1 - smoothCutoff (ρ - 1))) / 10 + lam * θ * (1 - smoothCutoff (ρ - 1))

def halfTransitionSlope : ℝ := (π - 3 / 5) / (4 * π)

def transitionSlope : ℝ := (π - 3 / 5) / (2 * π)

def Parameters.polarNormalCoord (k : Parameters) (s θ : ℝ) : ℝ := if π ≤ θ ∧ θ ≤ 3 * π then s else k.circleNormalCoord (exp (s + θ * I))

def Parameters.polarAngleCoord (k : Parameters) (s θ : ℝ) : ℝ :=
  if θ < π then blendedEndProfile halfTransitionSlope θ (k.shiftedLogRadius (exp (s + θ * I)))
  else if θ ≤ 3 * π then 3 / 10 + halfTransitionSlope * θ
  else π - blendedEndProfile halfTransitionSlope (4 * π - θ) (k.shiftedLogRadius (exp (s + θ * I)))

def Parameters.horizontalNegAngle (k : Parameters) (s θ : ℝ) : ℝ :=
  if θ < π then 2 * π - blendedEndProfile transitionSlope θ (k.shiftedLogRadius (exp (s + θ * I)))
  else π + blendedEndProfile transitionSlope (2 * π - θ) (k.shiftedLogRadius (exp (s + θ * I)))

def TwistData.IsHorizontalDeckTubeCoord {k : Parameters} (t : TwistData k) (p : ComplexTwoSpace) (y : CircleProdCircle × ℂ) : Prop := ∃ (s θ : ℝ) (m : ℤ),
  |s| < 1 ∧ 0 < θ ∧ θ < 4 * π ∧
  p.2 = exp ((s - k.negLogPeriod * t.rayTwist θ / 2 + m * k.negLogPeriod : ℝ) + θ * I) ∧
  (y.1.1 : ℂ) = unitVector p.1 * exp (π * t.sectionProfile (t.areaCoord (logNorm p.2)) * I) ∧
  y.1.2 = Circle.exp (k.polarAngleCoord s θ) ∧ y.2 = k.polarNormalCoord s θ + logNorm p.1 * I

def Parameters.IsHorizontalNegTubeCoord (k : Parameters) (p : ComplexTwoSpace) (y : CircleProdCircle × ℂ) : Prop := ∃ s θ : ℝ,
  |s| < 1 ∧ 0 < θ ∧ θ < 2 * π ∧ -p.2 = exp (s + θ * I) ∧
  (y.1.1 : ℂ) = -unitVector (k.normalizedCutoffOneSub (-p.2)) ^ 2 / unitVector p.1 ∧
  y.1.2 = Circle.exp (k.horizontalNegAngle s θ) ∧ y.2 = k.circleNormalCoord (-p.2) + logNorm p.1 * I

def condNegNormal (b : Bool) (y : CircleProdCircle × ℂ) : CircleProdCircle × ℂ := (y.1, if b then y.2 else -y.2)

def TwistData.IsTubeCoord {k : Parameters} (t : TwistData k) (a : LabeledPiece × ComplexTwoSpace) (y : CircleProdCircle × ℂ) : Prop := a.1.1 = .middle ∧
  ((∃ p ∈ k.tubeStrip .horizontalDeck 1, k.tubeChart .horizontalDeck p = a.2 ∧ t.IsHorizontalDeckTubeCoord p (condNegNormal a.1.2 y)) ∨
   (∃ p ∈ k.tubeStrip .horizontalNeg 1, k.tubeChart .horizontalNeg p = a.2 ∧ k.IsHorizontalNegTubeCoord p (condNegNormal (!a.1.2) y)))

structure GluedClosedManifold (k : Parameters) (t : TwistData k) (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] where
  pieceMap : LabeledPiece → ComplexTwoSpace → X
  tubularInvolution : TubularInvolution X
  tubeRadius : ℝ
  isQuotientPresentation : IsQuotientPresentation k.pieceDomain t.RelAfterSectors pieceMap
  isEtaleEquivalence : IsEtaleEquivalence k.pieceDomain t.RelAfterSectors
  involution_pieceMap : ∀ i, ∀ u ∈ k.pieceDomain i, tubularInvolution.involution (pieceMap i u) = pieceMap (swapLabel i) u
  tubeRadius_pos : 0 < tubeRadius
  tubeRadius_lt_half : tubeRadius < 1 / 2
  pieceMap_eq_tube_of_isTubeCoord : ∀ a y, t.IsTubeCoord a y → ‖y.2‖ < tubeRadius → pieceMap a.1 a.2 = tubularInvolution.tube (y.1, y.2 / tubeRadius)
  exists_isTubeCoord : ∀ y : CircleProdCircle × ℂ, ‖y.2‖ < tubeRadius → ∃ a, t.IsTubeCoord a y

end FourManifoldQuotient
