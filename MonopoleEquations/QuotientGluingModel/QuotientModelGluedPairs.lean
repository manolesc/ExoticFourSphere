import FourManifoldQuotient.CellHolonomy.FundamentalPieces
import MonopoleEquations.QuotientGluingModel.CoverCoordinatesAndCollar
open scoped ComplexConjugate Real
open Set Metric Complex unitInterval FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

open Classical in
def QuotientModel.closedPieceMap (M : QuotientModel g C X) (u : ComplexTwoSpace) : X :=
  if u ∈ g.middleDomain then M.pieceMap (.middle, true) u
  else if h : ∃ i κ, g.InSector i u κ then
    M.pieceMap ((g.sectors h.choose).endPiece, !(g.sectors h.choose).flipsLabel) h.choose_spec.choose
  else M.pieceMap (.middle, true) u

def QuotientModel.endCellChart (M : QuotientModel g C X) (i : Fin 2) (y : CircleProdCircle × (ℝ × ℝ)) : X :=
  M.pieceMap (![GluingPiece.firstEnd, GluingPiece.secondEnd] i, true) (polarPoint (g.heightUnit • y.2) y.1.1 y.1.2)

abbrev QuotientModel.offFixedPiece (M : QuotientModel g C X) : Set ComplexTwoSpace := offFixedLocus M.tubularInvolution (g.setOfLogRadiusGe 0) M.closedPieceMap
abbrev QuotientModel.offFixedPieceAwayFromCorners (M : QuotientModel g C X) : Set ComplexTwoSpace := offFixedLocus M.tubularInvolution g.middlePieceAwayFromCorners M.closedPieceMap
abbrev QuotientModel.SameQuotient (M : QuotientModel g C X) : ComplexTwoSpace → ComplexTwoSpace → Prop := SameQuotientImage M.tubularInvolution M.closedPieceMap

def QuotientModel.FaceGluedPair (M : QuotientModel g C X) (D D' : TubeFace) (W : ComplexTwoSpace → ComplexTwoSpace) (u u' : ComplexTwoSpace) : Prop :=
  ∃ p ∈ g.normalizedTubeDomain D, ‖p.1‖ = 1 ∧ u ∈ M.offFixedPieceAwayFromCorners ∧ u = g.normalizedTubeChart D p ∧ u' = g.normalizedTubeChart D' (W p)

def QuotientModel.HorizontalGluedPair (M : QuotientModel g C X) (u u' : ComplexTwoSpace) (d : ℝ) : Prop :=
  M.FaceGluedPair .horizontal .horizontalNegDeck horizontalGluingMap u u' ∧ d = π + arg (-u'.1 / u.1)
def QuotientModel.VerticalGluedPair (M : QuotientModel g C X) (u u' : ComplexTwoSpace) (d : ℝ) : Prop := M.FaceGluedPair .verticalInvDeck .vertical verticalGluingMap u u' ∧ d = 0
def QuotientModel.VerticalDeckFoldedPair (M : QuotientModel g C X) (u u' : ComplexTwoSpace) (d : ℝ) : Prop := M.FaceGluedPair .verticalDeck .verticalDeck verticalFoldingMap u u' ∧ d = π
def QuotientModel.VerticalInvFoldedPair (M : QuotientModel g C X) (u u' : ComplexTwoSpace) (d : ℝ) : Prop := M.FaceGluedPair .verticalInv .verticalInv verticalFoldingMap u u' ∧ d = π
def QuotientModel.HorizontalNegFoldedPair (M : QuotientModel g C X) (u u' : ComplexTwoSpace) (d : ℝ) : Prop :=
  ∃ p ∈ g.normalizedTubeDomain .horizontalNeg, ‖p.1‖ = 1 ∧ 1 < ‖p.2‖ ∧ u ∈ M.offFixedPieceAwayFromCorners ∧ u = g.normalizedTubeChart .horizontalNeg p ∧
    u' = g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap p) ∧
    d = -2 * g.twists.radialTwist (logNorm p.2) + arg (u'.1 / u.1 * exp ((2 * g.twists.radialTwist (logNorm p.2) : ℝ) * Complex.I))
def QuotientModel.HorizontalDeckFoldedPair (M : QuotientModel g C X) (u u' : ComplexTwoSpace) (d : ℝ) : Prop :=
  (∃ (N : ℂ) (s s' θ : ℝ), ‖N‖ = 1 ∧ -g.twists.angularTwist θ / 2 < g.areaCoord s ∧ g.areaCoord s ≤ 1 / 2 ∧
    g.areaCoord s ≤ 1 / 2 - g.twists.angularTwist θ ∧ g.areaCoord s' = -g.areaCoord s - g.twists.angularTwist θ ∧
    (N, exp (s + θ * Complex.I)) ∈ g.normalizedTubeDomain .horizontalDeck ∧ u ∈ M.offFixedPieceAwayFromCorners ∧
    u = g.normalizedTubeChart .horizontalDeck (N, exp (s + θ * Complex.I)) ∧
    u' = g.normalizedTubeChart .horizontalDeck (exp (-π * (g.twists.areaTwist (g.areaCoord s') - g.twists.areaTwist (g.areaCoord s) : ℝ) * Complex.I) / conj N,
      exp (s' + θ * Complex.I))) ∧ d = arg (u'.1 / u.1)

def ForallQuotientModel (Φ : ∀ (g : GluingData) (C : FixedCurveCollar g) (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X],
    QuotientModel g C X → Prop) : Prop :=
  ∀ g : GluingData, g.IsAdmissible → ∀ (C : FixedCurveCollar g) (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [ClosedFourManifold X]
    (M : QuotientModel g C X), Φ g C X M

def IsRelatedPairFamily {Y : Set ComplexTwoSpace} {R : ComplexTwoSpace → ComplexTwoSpace → Prop} (P : ComplexTwoSpace → ComplexTwoSpace → ℝ → Prop) : Prop :=
  ∃ f : RelatedPairFamily Y R, ∀ u u' d, f.HasPair u u' d ↔ P u u' d

def ClosedPieceMapCompatible : Prop := ForallQuotientModel fun g _ _ _ _ M =>
  IsCompact g.middlePieceAwayFromCorners ∧ g.middlePieceAwayFromCorners ⊆ g.middleDomain ∧ ContinuousOn M.closedPieceMap (g.setOfLogRadiusGe 0) ∧
  ∀ i, ∀ u ∈ g.setOfLogRadiusGe 0, ∀ κ, g.InSector i u κ → g.scaledLogNormRadius κ < 40 →
    κ ∈ g.endDomain ∧ M.closedPieceMap u = M.pieceMap ((g.sectors i).endPiece, !(g.sectors i).flipsLabel) κ

def OffFixedPieceCharacterization : Prop := ForallQuotientModel fun g _ _ _ _ M =>
  (∀ u ∈ g.setOfLogRadiusGe 0, 0 < g.truncLogRadius .horizontalNeg 1 u → 0 < g.truncLogRadius .horizontalDeck 1 u → u ∈ M.offFixedPiece) ∧
  (∀ u ∈ g.setOfLogRadiusGe 0, u ∉ g.middlePieceAwayFromCorners → u ∈ M.offFixedPiece) ∧
  (∀ p ∈ g.normalizedTubeDomain .horizontalNeg, ‖p.1‖ = 1 → g.normalizedTubeChart .horizontalNeg p ∈ g.middlePieceAwayFromCorners → (g.normalizedTubeChart .horizontalNeg p ∈ M.offFixedPiece ↔ ‖p.2‖ ≠ 1)) ∧
  ∀ (N : ℂ) (s θ : ℝ), ‖N‖ = 1 → (N, exp (s + θ * Complex.I)) ∈ g.normalizedTubeDomain .horizontalDeck →
    g.normalizedTubeChart .horizontalDeck (N, exp (s + θ * Complex.I)) ∈ g.middlePieceAwayFromCorners →
    (g.normalizedTubeChart .horizontalDeck (N, exp (s + θ * Complex.I)) ∈ M.offFixedPiece ↔ ¬ ∃ j : ℤ, 2 * g.areaCoord s + g.twists.angularTwist θ = j)

def cutLevel : TubeFace → Fin 3 → ℝ
  | .vertical => ![70, 0, 35] | .verticalDeck => ![70, 0, 70]
  | .verticalInv => ![35, 0, 35] | .verticalInvDeck => ![0, 35, 70]
  | .horizontal => ![0, 35, 0] | .horizontalDeck => ![0, 0, 0]
  | .horizontalNeg => ![35, 35, 0] | .horizontalNegDeck => ![0, 35, 0]
def TubeCoordMembership : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ (D : TubeFace) (p : ComplexTwoSpace), p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 →
  (g.scaledLogNorm p.1 < 50 → (p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.setOfLogRadiusGe 0 ↔
    0 ≤ g.scaledLogNorm p.1 ∧ ∀ j, 0 ≤ neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2))) ∧
  (‖p.1‖ = 1 → (p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.middlePieceAwayFromCorners ↔ ∀ j, cutLevel D j ≤ g.neighborOffset D j p.2)) ∧
  (0 ≤ g.scaledLogNorm p.1 → g.scaledLogNorm p.1 ≤ 1 → (∀ j, 0 ≤ neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)) →
    (∀ j, cutLevel D j = 0 ∨ 80 ≤ g.neighborOffset D j p.2) → p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.middlePieceAwayFromCorners)

def FaceBaseIsPathConnected : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ D : TubeFace, ∀ Z : Set (Circle × ℂ),
  (univ ×ˢ {w | w ≠ 0 ∧ w ≠ 1 ∧ ∀ j, cutLevel D j < g.neighborOffset D j w}) ⊆ Z →
  Z ⊆ univ ×ˢ {w | w ≠ 0 ∧ w ≠ 1 ∧ ∀ j, cutLevel D j ≤ g.neighborOffset D j w} → IsPathConnected Z

def HorizontalGluedPairFamily : Prop := ForallQuotientModel fun _ _ _ _ _ M => IsRelatedPairFamily (Y := M.offFixedPiece) (R := M.SameQuotient) M.HorizontalGluedPair
def VerticalPairFamilies : Prop := ForallQuotientModel fun _ _ _ _ _ M => IsRelatedPairFamily (Y := M.offFixedPiece) (R := M.SameQuotient) M.VerticalGluedPair ∧
  IsRelatedPairFamily (Y := M.offFixedPiece) (R := M.SameQuotient) M.VerticalDeckFoldedPair ∧ IsRelatedPairFamily (Y := M.offFixedPiece) (R := M.SameQuotient) M.VerticalInvFoldedPair
def HorizontalNegFoldedPairFamily : Prop := ForallQuotientModel fun _ _ _ _ _ M => IsRelatedPairFamily (Y := M.offFixedPiece) (R := M.SameQuotient) M.HorizontalNegFoldedPair
def HorizontalDeckFoldedPairFamily : Prop := ForallQuotientModel fun _ _ _ _ _ M => IsRelatedPairFamily (Y := M.offFixedPiece) (R := M.SameQuotient) M.HorizontalDeckFoldedPair

def SameQuotientEqvGenGluedPairs : Prop := ForallQuotientModel fun _ _ _ _ _ M => ∀ p ∈ M.offFixedPieceAwayFromCorners, ∀ p' ∈ M.offFixedPieceAwayFromCorners, M.SameQuotient p p' →
  Relation.EqvGen (fun u u' => ∃ d, M.HorizontalGluedPair u u' d ∨ M.VerticalGluedPair u u' d ∨ M.VerticalDeckFoldedPair u u' d ∨ M.VerticalInvFoldedPair u u' d ∨
    M.HorizontalNegFoldedPair u u' d ∨ M.HorizontalDeckFoldedPair u u' d) p p'

def EndCellChartCover : Prop := ForallQuotientModel fun g _ _ _ _ M =>
  (∀ i, Topology.IsOpenEmbedding
    (fun p : ↥((univ : Set CircleProdCircle) ×ˢ ball (0 : ℝ × ℝ) 40) => M.endCellChart i p.1)) ∧
  (∀ i j t t' r r', ‖r‖ < 40 → ‖r'‖ < 40 → M.endCellChart i (t, r) ≠ M.tubularInvolution.involution (M.endCellChart j (t', r')) ∧
    (M.endCellChart i (t, r) = M.endCellChart j (t', r') → i = j)) ∧
  ∀ x, (∃ p ∈ g.middlePieceAwayFromCorners, M.closedPieceMap p = x ∨ M.closedPieceMap p = M.tubularInvolution.involution x) ∨
    ∃ i t r, ‖r‖ ≤ 36 ∧ (M.endCellChart i (t, r) = x ∨ M.endCellChart i (t, r) = M.tubularInvolution.involution x)

def MidVerticalPairs : Prop := ForallQuotientModel fun g _ _ _ _ M => 0 < (Real.exp (-g.depth / 2)) ∧ (Real.exp (-g.depth / 2)) < 1 / 10 ∧
  (∀ u ∈ midFaceBaseRegion, ∀ ϑ, M.VerticalGluedPair (tubeAtInfinitySub (Real.exp (-g.depth / 2)) u ϑ) (tubeNearZeroOne (Real.exp (-g.depth / 2)) (FourManifoldQuotient.subThreeDivAddOne u) ϑ) 0) ∧
  (∀ w ∈ midFaceBaseRegion, ∀ ϑ, M.VerticalDeckFoldedPair (tubeNearZeroNegOne (Real.exp (-g.depth / 2)) w ϑ) (tubeNearZeroNegOne (Real.exp (-g.depth / 2)) (conjFractionalLinear w) (-ϑ)) π) ∧
  (∀ w ∈ midFaceBaseRegion, ∀ ϑ, M.VerticalInvFoldedPair (tubeAtInfinityAdd (Real.exp (-g.depth / 2)) w ϑ) (tubeAtInfinityAdd (Real.exp (-g.depth / 2)) (conjFractionalLinear w) (-ϑ)) π)

def MidHorizontalPairs : Prop := ForallQuotientModel fun _ _ _ _ _ M => ∃ z14 z24 : ℂ × Circle → ℂ,
  ContinuousOn z14 (midAnnularRegion ×ˢ univ) ∧ ContinuousOn z24 (midAnnularRegion ×ˢ univ) ∧
  (∀ x ∈ midAnnularRegion, ∀ ϑ, ‖z14 (x, ϑ)‖ < 1 / 4 ∧ 0 < (z14 (x, ϑ) / ϑ).re) ∧
  (∀ x ∈ midAnnularRegion, ∀ ϑ, ‖z24 (x, ϑ)‖ < 1 / 4 ∧ (z24 (x, ϑ) * x / ϑ).re < 0) ∧
  ∀ x ∈ midAnnularRegion, ∀ ϑ, M.HorizontalGluedPair (coordChange (x, -1 + x + z14 (x, ϑ)))
    (coordChange (-1 / conj x, 1 + -1 / conj x + z24 (x, ϑ))) π

def HorizontalPairJoinsFolds : Prop := ForallQuotientModel fun g _ _ _ _ M => ∃ w w' : ℂ,
  ‖w + 1‖ = 2 ∧ ‖w' + 1‖ = 2 ∧ w ≠ 1 ∧ w' ≠ 1 ∧
  (∀ ϑ : Circle, M.HorizontalGluedPair (tubeNearZeroNegOne (Real.exp (-g.depth / 2)) w ϑ) (tubeAtInfinityAdd (Real.exp (-g.depth / 2)) w' (-ϑ)) π) ∧
  (∀ v, ‖v + 1‖ = 2 → v.re ≤ w.re → ∀ ϑ, M.VerticalDeckFoldedPair (tubeNearZeroNegOne (Real.exp (-g.depth / 2)) v ϑ) (tubeNearZeroNegOne (Real.exp (-g.depth / 2)) v (-ϑ)) π) ∧
  (∀ v, ‖v + 1‖ = 2 → v.re ≤ w'.re → ∀ ϑ, M.VerticalInvFoldedPair (tubeAtInfinityAdd (Real.exp (-g.depth / 2)) v ϑ) (tubeAtInfinityAdd (Real.exp (-g.depth / 2)) v (-ϑ)) π)

def FirstEndCellArgLoop : Prop := ForallQuotientModel fun _ _ _ _ _ M =>
  ∃ (t : CircleProdCircle) (p1 p2 p2' p3 p3' p1' : ComplexTwoSpace) (d1 d2 d3 b1 b2 b3 : ℝ) (β1 β2 β3 : C(I, ComplexTwoSpace)),
    M.VerticalGluedPair p1 p2 d1 ∧ M.HorizontalGluedPair p3 p2' d2 ∧ M.VerticalInvFoldedPair p3' p1' d3 ∧
    IsArgChangePath β1 M.offFixedPiece p2 p2' b1 ∧ IsArgChangePath β2 M.offFixedPiece p3 p3' b2 ∧ IsArgChangePath β3 M.offFixedPiece p1' p1 b3 ∧
    ∀ s, β1 s ∈ cellSliceSet M.tubularInvolution M.closedPieceMap (M.endCellChart 0) t ∧ β2 s ∈ cellSliceSet M.tubularInvolution M.closedPieceMap (M.endCellChart 0) t ∧
      β3 s ∈ cellSliceSet M.tubularInvolution M.closedPieceMap (M.endCellChart 0) t

def SecondEndCellArgLoop : Prop := ForallQuotientModel fun _ _ _ _ _ M =>
  ∃ (t : CircleProdCircle) (p1 p2 p2' p3 p3' p1' : ComplexTwoSpace) (d1 d2 d3 b1 b2 b3 : ℝ) (β1 β2 β3 : C(I, ComplexTwoSpace)),
    M.VerticalDeckFoldedPair p1 p2 d1 ∧ M.HorizontalNegFoldedPair p2' p3 d2 ∧ M.VerticalGluedPair p3' p1' d3 ∧
    IsArgChangePath β1 M.offFixedPiece p2 p2' b1 ∧ IsArgChangePath β2 M.offFixedPiece p3 p3' b2 ∧ IsArgChangePath β3 M.offFixedPiece p1' p1 b3 ∧
    d1 + b1 + d2 + b2 + d3 + b3 = 2 * π ∧
    ∀ s, β1 s ∈ cellSliceSet M.tubularInvolution M.closedPieceMap (M.endCellChart 1) t ∧ β2 s ∈ cellSliceSet M.tubularInvolution M.closedPieceMap (M.endCellChart 1) t ∧
      β3 s ∈ cellSliceSet M.tubularInvolution M.closedPieceMap (M.endCellChart 1) t

def FoldedPairArgRelations : Prop := ForallQuotientModel fun _ _ _ _ _ M =>
  (∃ c1 c2 e1 e2 d d1 d2 d3, M.HorizontalDeckFoldedPair c1 c2 d ∧ M.HorizontalGluedPair c1 e1 d1 ∧ M.HorizontalGluedPair c2 e2 d2 ∧
    M.HorizontalNegFoldedPair e2 e1 d3 ∧ d + d2 + d3 - d1 = 0) ∧
  ∃ p p15 p45 d1 d2 d3, M.HorizontalDeckFoldedPair p45 p d1 ∧ M.HorizontalDeckFoldedPair p p15 d2 ∧ M.VerticalGluedPair p45 p15 d3 ∧ d1 + d2 - d3 = 0

def ExistsHalfMeridianPath : Prop := ForallQuotientModel fun _ _ _ _ _ M =>
  ∃ (t : CircleProdCircle) (r φ₀ : ℝ) (β : C(I, ComplexTwoSpace)) (p p' : ComplexTwoSpace) (d : ℝ), 0 < r ∧ r < 1 ∧
    M.HorizontalNegFoldedPair p p' d ∧ IsArgChangePath β M.offFixedPiece p p' d ∧
    ∀ s : I, M.closedPieceMap (β s) = M.tubularInvolution.tube (t, r * Circle.exp (φ₀ - π * s))

def ExistsThreeArcFixedCurveLoop : Prop := ForallQuotientModel fun _ _ _ _ _ M =>
  ∃ (t₁ : Circle) (z : ℂ) (φ : Fin 3 → C(I, ℝ)) (β : Fin 3 → C(I, ComplexTwoSpace))
    (c1 c2 e1 e2 p15 p45 : ComplexTwoSpace) (d1 d2 d3 b0 b1 b2 : ℝ), z ≠ 0 ∧ ‖z‖ < 1 ∧
    φ 0 1 = φ 1 0 ∧ φ 1 1 = φ 2 0 ∧ φ 2 1 - φ 0 0 = 2 * π ∧
    M.HorizontalGluedPair c1 e1 d1 ∧ M.HorizontalGluedPair c2 e2 d2 ∧ M.VerticalGluedPair p45 p15 d3 ∧
    IsArgChangePath (β 0) M.offFixedPiece e2 e1 b0 ∧ IsArgChangePath (β 1) M.offFixedPiece c1 p15 b1 ∧ IsArgChangePath (β 2) M.offFixedPiece p45 c2 b2 ∧
    b0 - d1 + b1 - d3 + b2 + d2 = 2 * π ∧
    ∀ (j : Fin 3) (s : I), ∃ η : ℂ, (η = 1 ∨ η = -1) ∧
      M.closedPieceMap (β j s) = M.tubularInvolution.tube ((t₁, Circle.exp (φ j s)), η * z)

def ExistsSkeletonWithMeridianExponent : Prop := ForallQuotientModel fun g _ _ _ _ M => g.ExistsRetractionFamily →
  ∃ S : FundamentalPiece M.tubularInvolution, ∀ A, S.meridianExponent A = A 1 1 + 4 * A 0 1

def MeridianGeneratesOfUnimodularFilling : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ (C : FixedCurveCollar g) (X : Type) [TopologicalSpace X]
  [ChartedSpace RealFourSpace X] [ClosedFourManifold X] (M : QuotientModel g C X) (A : Matrix (Fin 2) (Fin 2) ℤ) (Sg : Type)
  [TopologicalSpace Sg] [ChartedSpace RealFourSpace Sg] [ClosedFourManifold Sg] (Fl : QuotientFilling M.tubularInvolution A Sg),
  (A.det = 1 ∨ A.det = -1) → (A 1 1 + 4 * A 0 1 = 1 ∨ A 1 1 + 4 * A 0 1 = -1) →
  IsTorusTubeEmbedding Fl.solidTorusMap ∧ MeridianGenerates Fl.solidTorusMap

end MonopoleEquations.BubbleGluing
