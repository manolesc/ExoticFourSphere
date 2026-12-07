import MonopoleEquations.QuotientGluingModel.TubeAtlas
import FourManifoldQuotient.EtaleQuotientGluing.TubeFaces
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

structure TwistFunctions where
  angularTwist : ℝ → ℝ
  areaTwist : ℝ → ℝ
  radialTwist : ℝ → ℝ
  contDiff_angularTwist : ContDiff ℝ ∞ angularTwist
  monotone_angularTwist : Monotone angularTwist
  angularTwist_add_two_pi : ∀ θ, angularTwist (θ + 2 * π) = angularTwist θ + 1
  angularTwist_eq_zero : ∀ θ, 14 / 5 - 2 * π ≤ θ → θ ≤ 2 → angularTwist θ = 0
  contDiff_areaTwist : ContDiff ℝ ∞ areaTwist
  areaTwist_monotone : Monotone areaTwist
  areaTwist_add_one : ∀ S, areaTwist (S + 1) = areaTwist S + 1
  areaTwist_eq_zero : ∀ S, |S| ≤ 1 / 8 → areaTwist S = 0
  areaTwist_eq_half : ∀ S, |S - 1 / 2| ≤ 1 / 8 → areaTwist S = 1 / 2
  contDiff_radialTwist : ContDiff ℝ ∞ radialTwist
  radialTwist_antitone : Antitone radialTwist
  radialTwist_neg : ∀ s, radialTwist (-s) = -radialTwist s
  radialTwist_eq_zero : ∀ s, |s| ≤ 1 → radialTwist s = 0
  radialTwist_eq_neg_pi_div_two : ∀ s, 2 ≤ s → radialTwist s = -(π / 2)

structure GluingData where
  params : Parameters
  depth : ℝ
  twists : TwistFunctions
  areaCoord : ℝ → ℝ
  contDiff_areaCoord : ContDiff ℝ ∞ areaCoord
  deriv_areaCoord_pos : ∀ s, 0 < deriv areaCoord s
  areaCoord_neg : ∀ s, areaCoord (-s) = -areaCoord s
  areaCoord_add_depth : ∀ s, areaCoord (s + depth) = areaCoord s + 1
  abs_areaCoord_le_of_abs_le_one : ∀ s, |s| ≤ 1 → |areaCoord s| ≤ 1 / 8
  abs_areaCoord_sub_half_le : ∀ s, |s - depth / 2| ≤ depth / 100 → |areaCoord s - 1 / 2| ≤ 1 / 8

def smoothRampFromFour (s : ℝ) : ℝ := s * Real.smoothTransition (s - 4)
def neckProfileAtZero (f : ℂ) : ℝ := (smoothRampFromFour (-logNorm (localCoordAtOne f)) - smoothRampFromFour (-logNorm (transitionAtZero f))) / 4
def neckProfileAtInfinity (f : ℂ) : ℝ := (smoothRampFromFour (-logNorm (localCoordAtOne f)) - smoothRampFromFour (-logNorm (transitionAtInfinity f))) / 4

def cutoffRadius : ℝ := 1 / 100
def cutoffOneSubAtThreePoints (w : ℂ) : ℂ :=
  ((1 - smoothCutoff (1 / (cutoffRadius ^ 2 * normSq w)) : ℝ) - (1 - smoothCutoff (normSq w / cutoffRadius ^ 2) : ℝ) * w) /
    (1 - (smoothCutoff (normSq (w - 1) / cutoffRadius ^ 2) : ℝ) * (1 - w) / 2)

namespace GluingData
variable (g : GluingData)
def IsAdmissible : Prop := TubeAtlas g.params ∧ 1000 * g.params.neckLength ≤ g.depth
def expNegDepth : ℝ := Real.exp (-g.depth)
def expNegTwoThirdsDepth : ℝ := Real.exp (-2 * g.depth / 3)
def heightUnit : ℝ := g.depth / 1000
def scaledLogNorm (z : ℂ) : ℝ := logNorm z / g.heightUnit
def scaledLogNormRadius (κ : ComplexTwoSpace) : ℝ := ‖((g.scaledLogNorm κ.1, g.scaledLogNorm κ.2) : ℝ × ℝ)‖
def endDomain : Set ComplexTwoSpace := {κ | κ.1 ≠ 0 ∧ κ.2 ≠ 0 ∧ g.scaledLogNormRadius κ < 40}
def fromNormalized : TubeFace → ComplexTwoSpace → ComplexTwoSpace
  | .verticalInvDeck, p => (p.1 * (Real.exp (-g.depth / 2 - neckProfileAtInfinity p.2) : ℝ), p.2)
  | .vertical, p | .verticalDeck, p | .verticalInv, p => (p.1 * (Real.exp (-g.depth / 2 - neckProfileAtZero p.2) : ℝ), p.2)
  | .horizontal, p | .horizontalNegDeck, p => (p.1 * g.expNegDepth, p.2)
  | .horizontalDeck, p => (p.1 * g.expNegDepth ^ 3 / cutoffOneSubAtThreePoints p.2, p.2)
  | .horizontalNeg, p => (p.1 * g.expNegDepth * cutoffOneSubAtThreePoints p.2⁻¹ * exp (-(g.twists.radialTwist (logNorm p.2) / 2 : ℝ) * I),
      p.2 * exp (-(g.twists.radialTwist (logNorm p.2) : ℝ) * I))
def normalizedTubeChart (D : TubeFace) (p : ComplexTwoSpace) : ComplexTwoSpace := tubeChart g.params D (g.fromNormalized D p)
def normalizedTubeDomain (D : TubeFace) : Set ComplexTwoSpace := {p | p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ g.fromNormalized D p ∈ tubeDomain g.params D}
end GluingData

def horizontalGluingMap (p : ComplexTwoSpace) : ComplexTwoSpace := (-(conj p.1)⁻¹, conj p.2)
def verticalGluingMap (p : ComplexTwoSpace) : ComplexTwoSpace := (-p.1⁻¹, 1 - p.2⁻¹)
def verticalFoldingMap (p : ComplexTwoSpace) : ComplexTwoSpace := (-(conj p.1)⁻¹, 1 - conj p.2)
def horizontalNegFoldingMap (p : ComplexTwoSpace) : ComplexTwoSpace := ((conj p.1)⁻¹, (conj p.2)⁻¹)

structure Sector where
  chartFace : TubeFace
  adjacentFace : TubeFace
  endPiece : GluingPiece
  flipsLabel : Bool
  chart : ComplexTwoSpace → ComplexTwoSpace

namespace GluingData
variable (g : GluingData)
def HorizontalDeckFoldRel (p p' : ComplexTwoSpace) : Prop := ∃ (s s' θ : ℝ) (j : ℤ),
  p.2 = exp (s + θ * I) ∧ p'.2 = exp (s' + θ * I) ∧ g.areaCoord s' = -g.areaCoord s - g.twists.angularTwist θ + j ∧
  p'.1 = (-1) ^ j * exp (-π * (g.twists.areaTwist (-g.areaCoord s - g.twists.angularTwist θ) - g.twists.areaTwist (g.areaCoord s) : ℝ) * I) / conj p.1
def horizontalDeckPeriodMap (p : ComplexTwoSpace) : ComplexTwoSpace := (-p.1, g.expNegDepth * p.2)

def sectors : Fin 6 → Sector := ![
  ⟨.verticalInv, .verticalInvDeck, .firstEnd, false, fun p => (p.1 / g.expNegTwoThirdsDepth, localCoordAtOne p.2 / g.expNegTwoThirdsDepth)⟩,
  ⟨.vertical, .horizontalNegDeck, .firstEnd, false, fun p => (-g.expNegDepth / (g.expNegTwoThirdsDepth * p.1), g.expNegDepth ^ 2 / (g.expNegTwoThirdsDepth * p.1 ^ 2 * transitionAtZero p.2))⟩,
  ⟨.verticalInv, .horizontal, .firstEnd, true, fun p => (-g.expNegDepth / (g.expNegTwoThirdsDepth * conj p.1), -conj (transitionAtZero p.2) / g.expNegTwoThirdsDepth)⟩,
  ⟨.vertical, .verticalDeck, .secondEnd, false, fun p => (p.1 / g.expNegTwoThirdsDepth, localCoordAtOne p.2 / g.expNegTwoThirdsDepth)⟩,
  ⟨.verticalDeck, .horizontalNeg, .secondEnd, true, fun p =>
    (-g.expNegDepth / (g.expNegTwoThirdsDepth * conj p.1), -g.expNegDepth ^ 2 / (g.expNegTwoThirdsDepth * conj p.1 ^ 2 * conj (transitionAtZero p.2)))⟩,
  ⟨.verticalInvDeck, .horizontalNeg, .secondEnd, false, fun p => (-g.expNegDepth / (g.expNegTwoThirdsDepth * p.1), -transitionAtInfinity p.2 / g.expNegTwoThirdsDepth)⟩]
def InSector (i : Fin 6) (u κ : ComplexTwoSpace) : Prop := u ∈ tube g.params (g.sectors i).adjacentFace ∧
  ∃ p ∈ tubeDomain g.params (g.sectors i).chartFace, tubeChart g.params (g.sectors i).chartFace p = u ∧ κ = (g.sectors i).chart p
def setOfLogRadiusGe (t : ℝ) : Set ComplexTwoSpace := {u ∈ genericLocus | ∀ D : TubeFace, ∀ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u → t ≤ g.scaledLogNorm p.1}
def middleDomain : Set ComplexTwoSpace := {u ∈ genericLocus | (∀ D : TubeFace, ∀ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u → -1 < g.scaledLogNorm p.1) ∧
  ∀ i κ, g.InSector i u κ → 30 < g.scaledLogNormRadius κ}
def pieceDomain : LabeledPiece → Set ComplexTwoSpace
  | (.middle, _) => g.middleDomain
  | _ => g.endDomain
def TubeGluing (D D' : TubeFace) (flip : Bool) (W : ComplexTwoSpace → ComplexTwoSpace → Prop) (a b : LabeledPiece × ComplexTwoSpace) : Prop :=
  a.1.1 = .middle ∧ b.1.1 = .middle ∧ b.1.2 = xor a.1.2 flip ∧ a.2 ∈ g.middleDomain ∧ b.2 ∈ g.middleDomain ∧
  ∃ p ∈ g.normalizedTubeDomain D, ∃ p' ∈ g.normalizedTubeDomain D', g.normalizedTubeChart D p = a.2 ∧ g.normalizedTubeChart D' p' = b.2 ∧ g.scaledLogNorm p.1 < 1 ∧ W p p'
def PairGluing (a b : LabeledPiece × ComplexTwoSpace) : Prop :=
  g.TubeGluing .horizontal .horizontalNegDeck true (fun p p' => p' = horizontalGluingMap p) a b ∨ g.TubeGluing .verticalInvDeck .vertical false (fun p p' => p' = verticalGluingMap p) a b
def PairGluingSymm (a b : LabeledPiece × ComplexTwoSpace) : Prop := g.PairGluing a b ∨ g.PairGluing b a
def FoldGluing (a b : LabeledPiece × ComplexTwoSpace) : Prop :=
  g.TubeGluing .verticalDeck .verticalDeck true (fun p p' => p' = verticalFoldingMap p) a b ∨ g.TubeGluing .verticalInv .verticalInv true (fun p p' => p' = verticalFoldingMap p) a b ∨
  g.TubeGluing .horizontalNeg .horizontalNeg true (fun p p' => p' = horizontalNegFoldingMap p) a b ∨ g.TubeGluing .horizontalDeck .horizontalDeck true g.HorizontalDeckFoldRel a b
def SectorGluing (a b : LabeledPiece × ComplexTwoSpace) : Prop := ∃ i,
  a.1.1 = .middle ∧ b.1.1 = (g.sectors i).endPiece ∧ b.1.2 = xor a.1.2 (g.sectors i).flipsLabel ∧ a.2 ∈ g.middleDomain ∧ b.2 ∈ g.endDomain ∧
  g.InSector i a.2 b.2
def SectorGluingSymm (a b : LabeledPiece × ComplexTwoSpace) : Prop := g.SectorGluing a b ∨ g.SectorGluing b a
def RelAfterWalls := FoldedRel (IdentityRel g.pieceDomain) g.PairGluingSymm
def RelAfterFolds := FoldedRel g.RelAfterWalls g.FoldGluing
def RelAfterSectors := FoldedRel g.RelAfterFolds g.SectorGluingSymm
def truncLogRadius (D : TubeFace) (m : ℝ) (u : ComplexTwoSpace) : ℝ :=
  open Classical in
  if h : ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u then min (g.scaledLogNorm h.choose.1) m else m
def pairGluingCutoff (a : LabeledPiece × ComplexTwoSpace) : ℝ := if a.1.1 = .middle then
  min (min (g.truncLogRadius .horizontal 1 a.2) (g.truncLogRadius .horizontalNegDeck 1 a.2)) (min (g.truncLogRadius .verticalInvDeck 1 a.2) (g.truncLogRadius .vertical 1 a.2)) else 1
def foldCutoff (a : LabeledPiece × ComplexTwoSpace) : ℝ := if a.1.1 = .middle then
  min (min (g.truncLogRadius .verticalDeck 1 a.2) (g.truncLogRadius .verticalInv 1 a.2)) (min (g.truncLogRadius .horizontalNeg 1 a.2) (g.truncLogRadius .horizontalDeck 1 a.2)) else 1
open Classical in
def sectorCutoff (a : LabeledPiece × ComplexTwoSpace) : ℝ := if a.1.1 = .middle then
  (if h : ∃ κ, ∃ i, g.InSector i a.2 κ then min 1 ((g.scaledLogNormRadius h.choose - 35) / 5) else 1)
  else min 1 ((35 - g.scaledLogNormRadius a.2) / 5)

def neighborOffset : TubeFace → Fin 3 → ℂ → ℝ
  | .vertical, j, f => ![g.scaledLogNorm (transitionAtZero f) + 2000 / 3, g.scaledLogNorm (transitionAtInfinity f) + 3000, g.scaledLogNorm (localCoordAtOne f) + 2000 / 3] j
  | .verticalInvDeck, j, f => ![g.scaledLogNorm (transitionAtZero f) + 3000, g.scaledLogNorm (transitionAtInfinity f) + 2000 / 3, g.scaledLogNorm (localCoordAtOne f) + 2000 / 3] j
  | .verticalDeck, j, f | .verticalInv, j, f => ![g.scaledLogNorm (transitionAtZero f) + 2000 / 3, g.scaledLogNorm (transitionAtInfinity f) + 1000, g.scaledLogNorm (localCoordAtOne f) + 2000 / 3] j
  | .horizontal, j, w | .horizontalNegDeck, j, w => ![g.scaledLogNorm w + 500, 1000 / 3 - g.scaledLogNorm w, g.scaledLogNorm (localCoordAtOne w) + 2000] j
  | .horizontalDeck, j, w => ![g.scaledLogNorm w + 500, 500 - g.scaledLogNorm w, g.scaledLogNorm (localCoordAtOne w) + 1000] j
  | .horizontalNeg, j, w => ![g.scaledLogNorm w + 1000 / 3, 1000 / 3 - g.scaledLogNorm w, g.scaledLogNorm (localCoordAtOne w) + 1000] j
end GluingData

def neighbor : TubeFace → Fin 3 → TubeFace
  | .vertical => ![.horizontalNegDeck, .horizontalDeck, .verticalDeck] | .verticalInvDeck => ![.horizontalDeck, .horizontalNeg, .verticalInv]
  | .verticalDeck => ![.horizontalNeg, .horizontal, .vertical] | .verticalInv => ![.horizontal, .horizontalNegDeck, .verticalInvDeck]
  | .horizontal => ![.verticalDeck, .verticalInv, .horizontalDeck] | .horizontalNegDeck => ![.verticalInv, .vertical, .horizontalNeg]
  | .horizontalDeck => ![.vertical, .verticalInvDeck, .horizontal] | .horizontalNeg => ![.verticalInvDeck, .verticalDeck, .horizontalNegDeck]
def neighborLogRadius : TubeFace → Fin 3 → ℝ → ℝ → ℝ
  | .vertical, j, ρ, e | .verticalDeck, j, ρ, e | .verticalInv, j, ρ, e => ![3 * e / 4 + ρ, e, ρ / 2 + 3 * e / 8] j
  | .verticalInvDeck, j, ρ, e => ![e, 3 * e / 4 + ρ, ρ / 2 + 3 * e / 8] j
  | .horizontal, j, ρ, e => ![e, 3 * e / 4 + ρ / 4, e + ρ] j
  | .horizontalNegDeck, j, ρ, e => ![e, 3 * e / 4 + ρ / 4, e - ρ] j
  | .horizontalDeck, _, _, e => e
  | .horizontalNeg, j, ρ, e => ![3 * e / 4 + ρ / 4, 3 * e / 4 + ρ / 4, e] j
def logCellCoords : TubeFace → Fin 3 → ℝ → ℝ → ℝ × ℝ
  | .vertical, j, ρ, e => ![(e / 4 - ρ, -e / 2 - 2 * ρ), (31, 0), (ρ + e / 4, e)] j
  | .verticalDeck, j, ρ, e => ![(e / 4 - ρ, -e / 2 - 2 * ρ), (31, 0), (ρ + e / 4, 2 * ρ - e / 2)] j
  | .verticalInv, j, ρ, e => ![(e / 4 - ρ, e), (31, 0), (ρ + e / 4, e)] j
  | .verticalInvDeck, j, ρ, e => ![(31, 0), (e / 4 - ρ, e), (ρ + e / 4, 2 * ρ - e / 2)] j
  | .horizontal, j, ρ, e => ![(31, 0), (-e, ρ - e), (31, 0)] j
  | .horizontalNegDeck, j, ρ, e => ![(31, 0), (-e, -e - ρ), (31, 0)] j
  | .horizontalDeck, _, _, _ => (31, 0)
  | .horizontalNeg, j, ρ, e => ![(-e, ρ - e), (-e, -e - ρ), (31, 0)] j
def GluingData.tubeStrip (g : GluingData) (D : TubeFace) (m : ℝ) : Set ComplexTwoSpace :=
  {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1 ∧ -1 < g.scaledLogNorm p.1 ∧ g.scaledLogNorm p.1 < m ∧
    ∀ j, -1 < neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) ∧ 30 < ‖logCellCoords D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)‖}

end MonopoleEquations.BubbleGluing
