import FourManifoldQuotient.EtaleQuotientGluing.EtaleEquivalenceQuotient
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient

structure Parameters where
  cutoffRadius : ℝ
  neckLength : ℝ

def smallRadiusThenLargeLength : Filter Parameters :=
  (𝓝[>] (0 : ℝ)).bind fun c => Filter.atTop.map fun T => (⟨c, T⟩ : Parameters)

def tubeRadialLength : ℝ := 100
def smoothCutoff (t : ℝ) : ℝ := Real.smoothTransition (2 - t)
def unitVector (z : ℂ) : ℂ := z / (‖z‖ : ℝ)

def genericLocus : Set ComplexTwoSpace := {u | u.1 ≠ 0 ∧ u.2 ≠ 1 ∧ u.1 * u.2 ≠ 1 ∧ (1 + u.1) * u.2 ≠ 1}
def deckInvolution (u : ComplexTwoSpace) : ComplexTwoSpace := (u.1, u.2 / ((1 + u.1) * u.2 - 1))
def inversionSymmetry (u : ComplexTwoSpace) : ComplexTwoSpace := (u.1⁻¹, u.1 * u.2)
def negationSymmetry (u : ComplexTwoSpace) : ComplexTwoSpace := (-u.1, u.2 / (1 - u.1 * u.2))
def secondFibration (u : ComplexTwoSpace) : ℂ := -((1 + u.1) * u.2 - 1) / ((u.2 - 1) * (u.1 * u.2 - 1))

def localCoordAtOne (w : ℂ) : ℂ := 2 * (w - 1) / (w + 1)
def transitionAtZero (f : ℂ) : ℂ := 2 * f / (2 - f)
def transitionAtInfinity (f : ℂ) : ℂ := 2 / (2 * f - 1)
def cutoffOneSub (w : ℂ) : ℂ := (1 - smoothCutoff (16 / normSq w) : ℝ) - (1 - smoothCutoff (16 * normSq w) : ℝ) * w

namespace Parameters
variable (k : Parameters)
def gluingParam : ℝ := Real.exp (-2 * k.neckLength)
def periodSqrt : ℝ := Real.exp (-k.neckLength) * Real.sqrt k.cutoffRadius
def period : ℝ := k.gluingParam * k.cutoffRadius
def negLogPeriod : ℝ := -Real.log k.period
def cutoffNearOne (w : ℂ) : ℝ := smoothCutoff (normSq (w - 1) / k.cutoffRadius ^ 2)
def interpolatedNorm (w : ℂ) : ℝ := k.cutoffNearOne w * ‖localCoordAtOne w‖ + (1 - k.cutoffNearOne w) * k.cutoffRadius
def normalizedCutoffOneSub (w : ℂ) : ℂ := cutoffOneSub w / (1 - k.cutoffNearOne w * (1 - w) / 2)

def verticalTube (p : ComplexTwoSpace) : ComplexTwoSpace :=
  let x : ℂ := p.1 * (Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm p.2) : ℝ)
  let e : ℂ := k.cutoffNearOne p.2 * x * (1 + p.2)
  (x, -2 * (2 * (1 - p.2) - e) / (x * (4 * p.2 + e)))

def horizontalTube (p : ComplexTwoSpace) : ComplexTwoSpace :=
  let χ : ℂ := k.cutoffNearOne p.2
  let wb : ℂ := p.2 + χ * (p.2 - 1) ^ 2 / (3 - p.2)
  let n : ℂ := p.1 * (k.gluingParam * k.interpolatedNorm p.2 / k.cutoffRadius : ℝ)
  let z : ℂ := n * (2 * wb / cutoffOneSub wb) / (1 - n * ((1 - χ) / 2 - χ * wb / (1 - wb)))
  (wb - χ * z / 2, 2 / (2 - z))
end Parameters

inductive TubeFace | vertical | verticalDeck | verticalInv | verticalInvDeck | horizontal | horizontalDeck | horizontalNeg | horizontalNegDeck
  deriving DecidableEq

instance instFintypeTubeFace : Fintype TubeFace :=
  ⟨{.vertical, .verticalDeck, .verticalInv, .verticalInvDeck, .horizontal, .horizontalDeck, .horizontalNeg, .horizontalNegDeck}, fun x => by cases x <;> simp⟩

def negSnd (p : ComplexTwoSpace) : ComplexTwoSpace := (p.1, -p.2)

def Parameters.tubeChart (k : Parameters) : TubeFace → ComplexTwoSpace → ComplexTwoSpace
  | .vertical => k.verticalTube
  | .verticalDeck => deckInvolution ∘ k.verticalTube
  | .verticalInv => inversionSymmetry ∘ k.verticalTube
  | .verticalInvDeck => inversionSymmetry ∘ deckInvolution ∘ k.verticalTube
  | .horizontal => k.horizontalTube
  | .horizontalDeck => deckInvolution ∘ k.horizontalTube
  | .horizontalNeg => negationSymmetry ∘ k.horizontalTube ∘ negSnd
  | .horizontalNegDeck => deckInvolution ∘ negationSymmetry ∘ k.horizontalTube ∘ negSnd

def TubeFace.thirdPuncture : TubeFace → ℂ
  | .horizontalNeg | .horizontalNegDeck => -1
  | _ => 1

def TubeFace.chartDomain (D : TubeFace) : Set ComplexTwoSpace :=
  {p | p.1 ≠ 0 ∧ ‖p.1‖ < Real.exp tubeRadialLength ∧ p.2 ≠ 0 ∧ p.2 ≠ D.thirdPuncture}

def Parameters.tube (k : Parameters) (D : TubeFace) : Set ComplexTwoSpace := k.tubeChart D '' D.chartDomain

def Parameters.IsOrdinaryCorner (k : Parameters) (inf : Bool) (v : ℂ → ℂ) (p p' : ComplexTwoSpace) : Prop :=
  p'.2 = (if inf then (p.1 * k.periodSqrt)⁻¹ else p.1 * k.periodSqrt) ∧ p'.1 * k.gluingParam = v p.2

def Parameters.IsIndexTwoCorner (k : Parameters) (p p' : ComplexTwoSpace) : Prop :=
  ‖p.2 - 1‖ < k.cutoffRadius ∧ ‖p'.2 - 1‖ < k.cutoffRadius ∧
  p.1 * (Real.sqrt ‖localCoordAtOne p.2‖ : ℝ) = p'.1 * (Real.sqrt ‖localCoordAtOne p'.2‖ : ℝ) ∧
  localCoordAtOne p.2 * localCoordAtOne p'.2 = (p.1 * (Real.exp (-k.neckLength) * Real.sqrt ‖localCoordAtOne p.2‖ : ℝ)) ^ 2

def Parameters.IsCornerAtSignedOne (k : Parameters) (σ : ℂ) (p p' : ComplexTwoSpace) : Prop :=
  ‖σ * p.2 - 1‖ < k.cutoffRadius ∧ ‖σ * p'.2 - 1‖ < k.cutoffRadius ∧
  p.1 * (‖localCoordAtOne (σ * p.2)‖ : ℝ) = p'.1 * (‖localCoordAtOne (σ * p'.2)‖ : ℝ) ∧
  localCoordAtOne (σ * p.2) * localCoordAtOne (σ * p'.2) = p.1 * (k.gluingParam * ‖localCoordAtOne (σ * p.2)‖ / k.cutoffRadius : ℝ)

def Parameters.DirectedCorner (k : Parameters) : TubeFace → TubeFace → ComplexTwoSpace → ComplexTwoSpace → Prop
  | .vertical, .horizontalNegDeck | .verticalDeck, .horizontalNeg => k.IsOrdinaryCorner false transitionAtZero
  | .vertical, .horizontalDeck | .verticalDeck, .horizontal => k.IsOrdinaryCorner false transitionAtInfinity
  | .verticalInv, .horizontalNegDeck | .verticalInvDeck, .horizontalNeg => k.IsOrdinaryCorner true transitionAtZero
  | .verticalInv, .horizontal | .verticalInvDeck, .horizontalDeck => k.IsOrdinaryCorner true transitionAtInfinity
  | .vertical, .verticalDeck | .verticalInv, .verticalInvDeck => k.IsIndexTwoCorner
  | .horizontal, .horizontalDeck => k.IsCornerAtSignedOne 1
  | .horizontalNeg, .horizontalNegDeck => k.IsCornerAtSignedOne (-1)
  | _, _ => fun _ _ => False

def Parameters.truncatedLogRadius (k : Parameters) (D : TubeFace) (m : ℝ) (u : ComplexTwoSpace) : ℝ :=
  open Classical in
  if h : ∃ p ∈ D.chartDomain, k.tubeChart D p = u then min (Real.log ‖h.choose.1‖) m else m

end FourManifoldQuotient
