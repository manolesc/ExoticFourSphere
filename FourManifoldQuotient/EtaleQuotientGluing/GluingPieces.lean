import FourManifoldQuotient.EtaleQuotientGluing.NeckTubeModel

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient

structure TwistData (k : Parameters) where
  areaCoord : ℝ → ℝ
  rayTwist : ℝ → ℝ
  sectionProfile : ℝ → ℝ
  twistSign : ℤ
  surgeryCoeff : ℤ
  areaCoord_eq_div : ∀ s, areaCoord s = s / k.negLogPeriod
  contDiff_areaCoord : ContDiff ℝ ∞ areaCoord
  deriv_areaCoord_pos : ∀ s, 0 < deriv areaCoord s
  areaCoord_neg : ∀ s, areaCoord (-s) = -areaCoord s
  areaCoord_add_negLogPeriod : ∀ s, areaCoord (s + k.negLogPeriod) = areaCoord s + 1
  twistSign_eq_one_or_neg_one : twistSign = 1 ∨ twistSign = -1
  contDiff_rayTwist : ContDiff ℝ ∞ rayTwist
  monotone_twistSign_mul_rayTwist : Monotone fun θ => (twistSign : ℝ) * rayTwist θ
  rayTwist_add_two_pi : ∀ θ, rayTwist (θ + 2 * π) = rayTwist θ + twistSign
  rayTwist_eq_zero_of_mem_Icc : ∀ θ, 14 / 5 - 2 * π ≤ θ → θ ≤ 2 → rayTwist θ = 0
  contDiff_sectionProfile : ContDiff ℝ ∞ sectionProfile
  monotone_sectionProfile : Monotone sectionProfile
  sectionProfile_add_one : ∀ areaCoord, sectionProfile (areaCoord + 1) = sectionProfile areaCoord + 1
  sectionProfile_areaCoord_eq_zero : ∀ s, |s| ≤ 1 → sectionProfile (areaCoord s) = 0
  sectionProfile_areaCoord_eq_half : ∀ s, |s - k.negLogPeriod / 2| ≤ 2 → sectionProfile (areaCoord s) = 1 / 2

namespace Parameters
variable (k : Parameters)
def twistedNegInvConj (p : ComplexTwoSpace) : ComplexTwoSpace := (-(unitVector (k.normalizedCutoffOneSub p.2))⁻¹ ^ 2 / conj p.1, -(conj p.2)⁻¹)
def invOneSub (p : ComplexTwoSpace) : ComplexTwoSpace := (p.1⁻¹, 1 - p.2)
def negInvConjOneSubConj (p : ComplexTwoSpace) : ComplexTwoSpace := (-(conj p.1)⁻¹, 1 - conj p.2)
def negInvConjDivSubOne (p : ComplexTwoSpace) : ComplexTwoSpace := (-(conj p.1)⁻¹, conj p.2 / (conj p.2 - 1))
def twistedRatioInvConj (p : ComplexTwoSpace) : ComplexTwoSpace := ((unitVector (k.normalizedCutoffOneSub (-(conj p.2)⁻¹)) / unitVector (k.normalizedCutoffOneSub (-p.2))) ^ 2 / conj p.1, (conj p.2)⁻¹)
end Parameters

def TwistData.IsFoldRelated {k : Parameters} (t : TwistData k) (p p' : ComplexTwoSpace) : Prop := ∃ (s s' θ : ℝ) (j : ℤ),
  p.2 = exp (s + θ * I) ∧ p'.2 = exp (s' + θ * I) ∧ t.areaCoord s' = -t.areaCoord s - t.rayTwist θ + j ∧
  p'.1 = (-1) ^ j * exp (-π * (t.sectionProfile (-t.areaCoord s - t.rayTwist θ) - t.sectionProfile (t.areaCoord s) : ℝ) * I) / conj p.1

def cutoffIdentity (r : ℝ) : ℝ := r * smoothCutoff r
def symmetricTransition (r : ℝ) : ℝ := Real.smoothTransition (1 / 2 - r)
def logNorm (z : ℂ) : ℝ := Real.log ‖z‖
def momentSectorLinear (r₁ r₂ : ℝ) : ℝ × ℝ := (-4 * r₁, 2 * r₁ + 2 * r₂)
def momentSectorAntidiagonal (v h : ℝ) : ℝ × ℝ :=
  ((4 * v + cutoffIdentity h) - 2 * (h + 2 * cutoffIdentity v), (h + 2 * cutoffIdentity v) - (4 * v + cutoffIdentity h))
def momentSectorShear (v h : ℝ) : ℝ × ℝ := (4 * v + cutoffIdentity h, (h + 2 * cutoffIdentity v) - (4 * v + cutoffIdentity h))
def polarPoint (m : ℝ × ℝ) (a b : ℂ) : ComplexTwoSpace := ((Real.exp m.1 : ℝ) * a, (Real.exp m.2 : ℝ) * b)
def logNormPair (κ : ComplexTwoSpace) : ℝ := ‖((logNorm κ.1, logNorm κ.2) : ℝ × ℝ)‖

inductive GluingPiece | middle | firstEnd | secondEnd
  deriving DecidableEq
instance instFintypeGluingPiece : Fintype GluingPiece := ⟨{.middle, .firstEnd, .secondEnd}, fun x => by cases x <;> simp⟩
abbrev LabeledPiece : Type := GluingPiece × Bool

structure Sector where
  sourceFace : TubeFace
  secondFace : TubeFace
  endPiece : GluingPiece
  labelFlip : Bool
  cellChart : ComplexTwoSpace → ComplexTwoSpace → ComplexTwoSpace

def sectors (l : ℤ) : Fin 6 → Sector := ![
  ⟨.verticalInv, .verticalInvDeck, .firstEnd, false, fun p p' =>
    polarPoint (momentSectorLinear (logNorm p.1) (logNorm p'.1)) (unitVector (-localCoordAtOne p.2) / unitVector p.1) (unitVector (-localCoordAtOne p.2))⟩,
  ⟨.vertical, .horizontalNegDeck, .firstEnd, false, fun p p' =>
    polarPoint (momentSectorAntidiagonal (logNorm p.1) (logNorm p'.1)) (unitVector p.1 * unitVector p'.1)⁻¹ (unitVector p.1 ^ 2 * unitVector p'.1)⁻¹⟩,
  ⟨.verticalInv, .horizontal, .firstEnd, true, fun p p' =>
    polarPoint (momentSectorShear (logNorm p.1) (logNorm p'.1)) (unitVector p.1 * unitVector p'.1)⁻¹ (-(unitVector p'.1)⁻¹)⟩,
  ⟨.vertical, .verticalDeck, .secondEnd, false, fun p p' =>
    polarPoint (momentSectorLinear (logNorm p.1) (logNorm p'.1))
      (unitVector (-localCoordAtOne p.2) / unitVector p.1 * exp (π * ((2 * l + 1) * symmetricTransition (logNorm p.1) : ℝ) * I)) (unitVector (-localCoordAtOne p.2))⟩,
  ⟨.verticalDeck, .horizontalNeg, .secondEnd, true, fun p p' =>
    polarPoint (momentSectorAntidiagonal (logNorm p.1) (logNorm p'.1)) (-(unitVector p.1 * unitVector p'.1)) (unitVector p.1 ^ 2 * unitVector p'.1)⟩,
  ⟨.verticalInvDeck, .horizontalNeg, .secondEnd, false, fun p p' =>
    polarPoint (momentSectorShear (logNorm p.1) (logNorm p'.1))
      (unitVector p.1 * unitVector p'.1 * exp (π * ((2 * l + 1) * symmetricTransition (-logNorm p.1) : ℝ) * I)) (unitVector p'.1)⟩]

def Parameters.InSectorCorner (k : Parameters) (σ : Sector) (u κ : ComplexTwoSpace) : Prop :=
  ∃ p ∈ σ.sourceFace.chartDomain, ∃ p' ∈ σ.secondFace.chartDomain, k.tubeChart σ.sourceFace p = u ∧ k.tubeChart σ.secondFace p' = u ∧ κ = σ.cellChart p p'

def Parameters.truncatedPiece (k : Parameters) : Set ComplexTwoSpace :=
  {u ∈ genericLocus | (∀ D : TubeFace, ∀ p ∈ D.chartDomain, k.tubeChart D p = u → -1 < logNorm p.1) ∧
    ∀ i κ, k.InSectorCorner (sectors 0 i) u κ → 30 < logNormPair κ}
def endPieceDomain : Set ComplexTwoSpace := {κ | κ.1 ≠ 0 ∧ κ.2 ≠ 0 ∧ logNormPair κ < 40}
def Parameters.pieceDomain (k : Parameters) : LabeledPiece → Set ComplexTwoSpace
  | (.middle, _) => k.truncatedPiece
  | _ => endPieceDomain

def Parameters.StripGluing (k : Parameters) (D D' : TubeFace) (flip : Bool) (W : ComplexTwoSpace → ComplexTwoSpace → Prop) (a b : LabeledPiece × ComplexTwoSpace) : Prop :=
  a.1.1 = .middle ∧ b.1.1 = .middle ∧ b.1.2 = xor a.1.2 flip ∧ a.2 ∈ k.truncatedPiece ∧ b.2 ∈ k.truncatedPiece ∧
  ∃ p ∈ D.chartDomain, ∃ p' ∈ D'.chartDomain, k.tubeChart D p = a.2 ∧ k.tubeChart D' p' = b.2 ∧ logNorm p.1 < 1 ∧ W p p'

def Parameters.CrossTubeGluing (k : Parameters) (a b : LabeledPiece × ComplexTwoSpace) : Prop :=
  k.StripGluing .horizontal .horizontalNegDeck true (fun p p' => p' = k.twistedNegInvConj p) a b ∨ k.StripGluing .verticalInvDeck .vertical false (fun p p' => p' = Parameters.invOneSub p) a b
def Parameters.SymmCrossTubeGluing (k : Parameters) (a b : LabeledPiece × ComplexTwoSpace) : Prop := k.CrossTubeGluing a b ∨ k.CrossTubeGluing b a
def TwistData.SelfTubeGluing {k : Parameters} (t : TwistData k) (a b : LabeledPiece × ComplexTwoSpace) : Prop :=
  k.StripGluing .verticalDeck .verticalDeck true (fun p p' => p' = Parameters.negInvConjOneSubConj p) a b ∨ k.StripGluing .verticalInv .verticalInv true (fun p p' => p' = Parameters.negInvConjDivSubOne p) a b ∨
  k.StripGluing .horizontalNeg .horizontalNeg true (fun p p' => p' = k.twistedRatioInvConj p) a b ∨ k.StripGluing .horizontalDeck .horizontalDeck true t.IsFoldRelated a b
def TwistData.SectorGluing {k : Parameters} (t : TwistData k) (a b : LabeledPiece × ComplexTwoSpace) : Prop := ∃ i,
  a.1.1 = .middle ∧ b.1.1 = (sectors t.surgeryCoeff i).endPiece ∧ b.1.2 = xor a.1.2 (sectors t.surgeryCoeff i).labelFlip ∧ a.2 ∈ k.truncatedPiece ∧ b.2 ∈ endPieceDomain ∧
  k.InSectorCorner (sectors t.surgeryCoeff i) a.2 b.2
def TwistData.SymmSectorGluing {k : Parameters} (t : TwistData k) (a b : LabeledPiece × ComplexTwoSpace) : Prop := t.SectorGluing a b ∨ t.SectorGluing b a

def Parameters.RelAfterCrossTubes (k : Parameters) := FoldedRel (IdentityRel k.pieceDomain) k.SymmCrossTubeGluing
def TwistData.RelAfterSelfTubes {k : Parameters} (t : TwistData k) := FoldedRel k.RelAfterCrossTubes t.SelfTubeGluing
def TwistData.RelAfterSectors {k : Parameters} (t : TwistData k) := FoldedRel t.RelAfterSelfTubes t.SymmSectorGluing

def swapLabel (i : LabeledPiece) : LabeledPiece := (i.1, !i.2)

end FourManifoldQuotient
