import FourManifoldQuotient.EtaleQuotientGluing.GluingPieces
import FourManifoldQuotient.TubeShearCutoffs.CutoffShearAndTubeProperties
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

def negInversionSymmetry (u : ComplexTwoSpace) : ComplexTwoSpace := deckInvolution (inversionSymmetry (negationSymmetry u))
def tubeRadius (k : Parameters) : ℝ := Real.exp (tubeRadialLength - k.neckLength)

def verticalTubeChart (k : Parameters) (p : ComplexTwoSpace) : ComplexTwoSpace :=
  let e : ℂ := k.cutoffNearOne p.2 * p.1 * (1 + p.2)
  (p.1, -2 * (2 * (1 - p.2) - e) / (p.1 * (4 * p.2 + e)))
def horizontalCoefficient (k : Parameters) (w : ℂ) : ℂ := (1 - k.cutoffNearOne w) * cutoffOneSub w + k.cutoffNearOne w * (1 - 2 * w)
def horizontalZCoord (k : Parameters) (p : ComplexTwoSpace) : ℂ := 4 * p.2 * p.1 / (2 - p.1 * horizontalCoefficient k p.2)
def horizontalTubeChart (k : Parameters) (p : ComplexTwoSpace) : ComplexTwoSpace := (p.2 * (1 - k.cutoffNearOne p.2 * horizontalZCoord k p / 2), 2 / (2 - horizontalZCoord k p))

def tubeChart (k : Parameters) : TubeFace → ComplexTwoSpace → ComplexTwoSpace
  | .vertical => verticalTubeChart k
  | .verticalInvDeck => negInversionSymmetry ∘ verticalTubeChart k
  | .verticalDeck => deckInvolution ∘ verticalTubeChart k
  | .verticalInv => negInversionSymmetry ∘ deckInvolution ∘ verticalTubeChart k
  | .horizontal => horizontalTubeChart k
  | .horizontalNegDeck => negInversionSymmetry ∘ horizontalTubeChart k
  | .horizontalDeck => deckInvolution ∘ horizontalTubeChart k
  | .horizontalNeg => negInversionSymmetry ∘ deckInvolution ∘ horizontalTubeChart k

def verticalTubeDomain (k : Parameters) : Set ComplexTwoSpace := {p | p.1 ≠ 0 ∧ ‖p.1‖ < tubeRadius k * Real.sqrt (k.interpolatedNorm p.2) ∧ p.2 ≠ 0 ∧ p.2 ≠ 1}
def horizontalTubeDomain (k : Parameters) : Set ComplexTwoSpace := {p | p.1 ≠ 0 ∧ ‖p.1‖ * max 1 ‖p.2‖ < tubeRadius k ∧ p.2 ≠ 0 ∧ p.2 ≠ 1}
def tubeDomain (k : Parameters) : TubeFace → Set ComplexTwoSpace
  | .vertical | .verticalInvDeck | .verticalDeck | .verticalInv => verticalTubeDomain k
  | _ => horizontalTubeDomain k
def tube (k : Parameters) (D : TubeFace) : Set ComplexTwoSpace := tubeChart k D '' tubeDomain k D

def IsCornerZeroInfinity (p p' : ComplexTwoSpace) : Prop := p.1 = transitionAtInfinity p'.2 ∧ p.2 = p'.1
def IsCornerInfinityZero (p p' : ComplexTwoSpace) : Prop := p'.1 = -p.2⁻¹ ∧ transitionAtZero p'.2 = -(p.1 * p.2)
def IsCornerIndexTwo (k : Parameters) (p p' : ComplexTwoSpace) : Prop :=
  ‖p.2 - 1‖ < k.cutoffRadius ∧ ‖p'.2 - 1‖ < k.cutoffRadius ∧ p.1 = p'.1 ∧ localCoordAtOne p.2 * localCoordAtOne p'.2 = p.1 ^ 2
def IsNodeCorner (k : Parameters) (p p' : ComplexTwoSpace) : Prop :=
  ‖p.2 - 1‖ < k.cutoffRadius ∧ ‖p'.2 - 1‖ < k.cutoffRadius ∧ p.1 = -localCoordAtOne p'.2 ∧ p'.1 = -localCoordAtOne p.2

def IsCornerGluing (k : Parameters) : TubeFace → TubeFace → ComplexTwoSpace → ComplexTwoSpace → Prop
  | .horizontal, .verticalDeck | .horizontalNegDeck, .verticalInv | .horizontalDeck, .vertical | .horizontalNeg, .verticalInvDeck => IsCornerZeroInfinity
  | .horizontal, .verticalInv | .horizontalNegDeck, .vertical | .horizontalDeck, .verticalInvDeck | .horizontalNeg, .verticalDeck => IsCornerInfinityZero
  | .vertical, .verticalDeck | .verticalInvDeck, .verticalInv => IsCornerIndexTwo k
  | .horizontal, .horizontalDeck | .horizontalNegDeck, .horizontalNeg => IsNodeCorner k
  | _, _ => fun _ _ => False

def TubesAreOpenCharts (k : Parameters) : Prop := ∀ D : TubeFace, IsOpen (tubeDomain k D) ∧
  MapsTo (tubeChart k D) (tubeDomain k D) genericLocus ∧ InjOn (tubeChart k D) (tubeDomain k D) ∧ ∀ p ∈ tubeDomain k D, IsSmoothLocalDiffeomorphAt (tubeChart k D) p
def TubeOverlapsAtCorners (k : Parameters) : Prop := ∀ D D' : TubeFace, D ≠ D' → ∀ p ∈ tubeDomain k D, ∀ p' ∈ tubeDomain k D',
  (tubeChart k D p = tubeChart k D' p' ↔ IsCornerGluing k D D' p p' ∨ IsCornerGluing k D' D p' p)
def relativeNormalSize (k : Parameters) : TubeFace → ComplexTwoSpace → ℝ
  | .vertical, p | .verticalInvDeck, p | .verticalDeck, p | .verticalInv, p => ‖p.1‖ / Real.sqrt (k.interpolatedNorm p.2)
  | _, p => ‖p.1‖ * max 1 ‖p.2‖
def SmallTubesAreClosed (k : Parameters) : Prop := ∀ (D : TubeFace) (m : ℝ), m < tubeRadius k →
  IsClosedInGenericLocus (tubeChart k D '' {p | p ∈ tubeDomain k D ∧ relativeNormalSize k D p ≤ m})
def ComplementOfTubesIsCompact (k : Parameters) : Prop := ∀ m : ℝ, 0 < m → m < tubeRadius k →
  IsCompact {u ∈ genericLocus | ∀ D : TubeFace, ∀ p ∈ tubeDomain k D, tubeChart k D p = u → m ≤ relativeNormalSize k D p}

structure TubeAtlas (k : Parameters) : Prop where
  isSmall : k.IsSmall (1 / 1000)
  tubesAreOpenCharts : TubesAreOpenCharts k
  tubeOverlapsAtCorners : TubeOverlapsAtCorners k
  smallTubesAreClosed : SmallTubesAreClosed k
  complementOfTubesIsCompact : ComplementOfTubesIsCompact k

structure IsOrderFourSymmetry : Prop where
  mapsTo : MapsTo negInversionSymmetry genericLocus genericLocus
  sq_eq_deckInvolution : ∀ u ∈ genericLocus, negInversionSymmetry (negInversionSymmetry u) = deckInvolution u ∧ negInversionSymmetry (deckInvolution u) = deckInvolution (negInversionSymmetry u) ∧ deckInvolution (deckInvolution u) = u
  isSmoothLocalDiffeomorphAt : ∀ u ∈ genericLocus, IsSmoothLocalDiffeomorphAt negInversionSymmetry u
  fst_apply : ∀ u, (negInversionSymmetry u).1 = -u.1⁻¹ ∧ (deckInvolution u).1 = u.1
  secondFibration_eq_inv : ∀ u ∈ genericLocus, secondFibration (negInversionSymmetry u) = (secondFibration u)⁻¹
def VerticalTubeEqRescaledChart : Prop := ∀ k : Parameters, 0 < k.cutoffRadius → k.cutoffRadius < 1 / 4 → ∀ p : ComplexTwoSpace, p.2 ≠ 1 →
  let N : ℂ := p.1 / (Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm p.2) : ℝ)
  verticalTubeChart k p = k.verticalTube (N, p.2) ∧ (p ∈ verticalTubeDomain k ↔ (N, p.2) ∈ TubeFace.chartDomain .vertical)
def HorizontalTubeEstimates : Prop := ∀ a : ℝ, 0 < a → ∀ᶠ k in smallRadiusThenLargeLength, ∀ p ∈ horizontalTubeDomain k,
  horizontalTubeChart k p ∈ genericLocus ∧ horizontalZCoord k p ≠ 0 ∧ ‖horizontalZCoord k p‖ < a * k.cutoffRadius ^ 2 ∧ ‖p.1 * horizontalCoefficient k p.2‖ < a ∧
    ‖horizontalZCoord k p - 2 * p.2 * p.1‖ ≤ a * ‖p.2 * p.1‖ ∧ 1 < ‖secondFibration (horizontalTubeChart k p)‖
def HorizontalShearInvertible : Prop := ∀ᶠ k : Parameters in smallRadiusThenLargeLength, ∃ g, k.IsShearInverse (fun z w => w * (1 - k.cutoffNearOne w * z / 2)) g
def VerticalTubeIsChart : Prop := ∀ᶠ k in smallRadiusThenLargeLength, IsOpen (verticalTubeDomain k) ∧ MapsTo (verticalTubeChart k) (verticalTubeDomain k) genericLocus ∧
  InjOn (verticalTubeChart k) (verticalTubeDomain k) ∧ ∀ p ∈ verticalTubeDomain k, IsSmoothLocalDiffeomorphAt (verticalTubeChart k) p
def HorizontalTubeIsChart : Prop := ∀ᶠ k in smallRadiusThenLargeLength, IsOpen (horizontalTubeDomain k) ∧ MapsTo (horizontalTubeChart k) (horizontalTubeDomain k) genericLocus ∧
  InjOn (horizontalTubeChart k) (horizontalTubeDomain k) ∧ ∀ p ∈ horizontalTubeDomain k, IsSmoothLocalDiffeomorphAt (horizontalTubeChart k) p
def TubePairOverlapsAtCorners (k : Parameters) (D D' : TubeFace) : Prop := ∀ p ∈ tubeDomain k D, ∀ p' ∈ tubeDomain k D',
  (tubeChart k D p = tubeChart k D' p' ↔ IsCornerGluing k D D' p p' ∨ IsCornerGluing k D' D p' p)
def VerticalCornerOverlaps : Prop := ∀ᶠ k in smallRadiusThenLargeLength, TubePairOverlapsAtCorners k .vertical .verticalDeck ∧ TubePairOverlapsAtCorners k .vertical .verticalInvDeck ∧ TubePairOverlapsAtCorners k .vertical .verticalInv
def HorizontalCornerOverlaps : Prop := ∀ᶠ k in smallRadiusThenLargeLength, TubePairOverlapsAtCorners k .horizontal .horizontalDeck ∧ TubePairOverlapsAtCorners k .horizontal .horizontalNegDeck ∧ TubePairOverlapsAtCorners k .horizontal .horizontalNeg
def MixedCornerOverlapsAtZero : Prop := ∀ᶠ k in smallRadiusThenLargeLength, TubePairOverlapsAtCorners k .horizontal .verticalDeck ∧ TubePairOverlapsAtCorners k .horizontal .vertical
def MixedCornerOverlapsAtInfinity : Prop := ∀ᶠ k in smallRadiusThenLargeLength, TubePairOverlapsAtCorners k .horizontal .verticalInv ∧ TubePairOverlapsAtCorners k .horizontal .verticalInvDeck
def SmallVerticalTubesClosed : Prop := ∀ᶠ k in smallRadiusThenLargeLength, ∀ m : ℝ, m < tubeRadius k →
  IsClosedInGenericLocus (verticalTubeChart k '' {p | p ∈ verticalTubeDomain k ∧ relativeNormalSize k .vertical p ≤ m})
def SmallHorizontalTubesClosed : Prop := ∀ᶠ k in smallRadiusThenLargeLength, ∀ m : ℝ, m < tubeRadius k →
  IsClosedInGenericLocus (horizontalTubeChart k '' {p | p ∈ horizontalTubeDomain k ∧ relativeNormalSize k .horizontal p ≤ m})
def EndNearOneInHorizontalTube : Prop := ∀ᶠ k in smallRadiusThenLargeLength, ∀ m : ℝ, 0 < m → m < tubeRadius k → ∀ η : ℝ, 0 < η → ∃ η' > 0, ∀ u ∈ genericLocus,
  η ≤ ‖u.1‖ → ‖u.1‖ ≤ η⁻¹ → ‖u.2 - 1‖ < η' → ∃ p ∈ horizontalTubeDomain k, relativeNormalSize k .horizontal p < m ∧ horizontalTubeChart k p = u
def EventuallyComplementCompact : Prop := ∀ᶠ k in smallRadiusThenLargeLength, ComplementOfTubesIsCompact k
def EventuallyTubeAtlas : Prop := ∀ᶠ k in smallRadiusThenLargeLength, TubeAtlas k

end MonopoleEquations.BubbleGluing
