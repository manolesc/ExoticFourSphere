import MonopoleEquations.QuotientGluingModel.BubbleGluingData
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

namespace GluingData
variable (g : GluingData)
def normalizedHorizontalGluingMap (p : ComplexTwoSpace) : ComplexTwoSpace := (-g.expNegDepth ^ 2 / conj p.1, conj p.2)
def normalizedVerticalGluingMap (p : ComplexTwoSpace) : ComplexTwoSpace := (-g.expNegDepth / p.1, 1 - p.2⁻¹)
def normalizedVerticalFoldingMap (p : ComplexTwoSpace) : ComplexTwoSpace := (-g.expNegDepth / conj p.1, 1 - conj p.2)

structure CutoffProfileProperties : Prop where
  depth_ge : 100000 ≤ g.depth
  tubeRadius_bounds : tubeRadius g.params < g.params.cutoffRadius ^ 4 / 1000 ∧ 0 < g.params.cutoffRadius ∧ g.params.cutoffRadius < 1 / 1000 ∧ Real.exp (-g.depth / 1000) < tubeRadius g.params
  contDiffAt_cutoffOneSub : ∀ w, w ≠ 0 → ContDiffAt ℝ ∞ cutoffOneSubAtThreePoints w
  cutoffOneSub_ne_zero : ∀ w, w ≠ 0 → w ≠ 1 → cutoffOneSubAtThreePoints w ≠ 0
  cutoffOneSub_conj : ∀ w, cutoffOneSubAtThreePoints (conj w) = conj (cutoffOneSubAtThreePoints w)
  cutoffOneSub_eq_one_of_norm_le : ∀ w, w ≠ 0 → ‖w‖ ≤ cutoffRadius → cutoffOneSubAtThreePoints w = 1
  cutoffOneSub_eq_neg_of_le_norm : ∀ w, cutoffRadius⁻¹ ≤ ‖w‖ → cutoffOneSubAtThreePoints w = -w
  cutoffOneSub_eq_neg_localCoordAtOne : ∀ w, ‖w - 1‖ ≤ cutoffRadius → cutoffOneSubAtThreePoints w = -localCoordAtOne w
  cutoffOneSub_eq_one_sub : ∀ w, 2 * cutoffRadius ≤ ‖w‖ → ‖w‖ ≤ (2 * cutoffRadius)⁻¹ → 2 * cutoffRadius ≤ ‖w - 1‖ → cutoffOneSubAtThreePoints w = 1 - w
  norm_cutoffOneSub_comparable : ∀ w, w ≠ 0 → ‖1 - w‖ / 2 ≤ ‖cutoffOneSubAtThreePoints w‖ ∧ ‖cutoffOneSubAtThreePoints w‖ ≤ 2 * ‖1 - w‖
  smoothRamp_eq_zero_of_le : ∀ s, s ≤ 4 → smoothRampFromFour s = 0
  smoothRamp_eq_self_of_le : ∀ s, 5 ≤ s → smoothRampFromFour s = s
  smoothRamp_nonneg_and_le_max : ∀ s, 0 ≤ smoothRampFromFour s ∧ smoothRampFromFour s ≤ max s 0
  contDiffAt_neckProfiles : ∀ f, f ≠ 0 → f ≠ 1 → ContDiffAt ℝ ∞ neckProfileAtZero f ∧ ContDiffAt ℝ ∞ neckProfileAtInfinity f

structure FromNormalizedProperties : Prop where
  bijOn_fromNormalized : ∀ D, BijOn (g.fromNormalized D) {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1} {p | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ 1}
  isSmoothLocalDiffeomorphAt_fromNormalized : ∀ D (p : ComplexTwoSpace), p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → IsSmoothLocalDiffeomorphAt (g.fromNormalized D) p
  fst_ne_zero_of_mem_normalizedTubeDomain : ∀ D, ∀ p ∈ g.normalizedTubeDomain D, p.1 ≠ 0
  exists_fromNormalized_eq : ∀ D, ∀ p ∈ tubeDomain g.params D, ∃ p' ∈ g.normalizedTubeDomain D, g.fromNormalized D p' = p
  fromNormalized_horizontalGluingMap : ∀ p : ComplexTwoSpace, p.1 ≠ 0 → g.fromNormalized .horizontalNegDeck (horizontalGluingMap p) = g.normalizedHorizontalGluingMap (g.fromNormalized .horizontal p)
  fromNormalized_verticalGluingMap : ∀ p : ComplexTwoSpace, p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → g.fromNormalized .vertical (verticalGluingMap p) = g.normalizedVerticalGluingMap (g.fromNormalized .verticalInvDeck p)
  fromNormalized_verticalFoldingMap : ∀ p : ComplexTwoSpace, p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 →
    g.fromNormalized .verticalDeck (verticalFoldingMap p) = g.normalizedVerticalFoldingMap (g.fromNormalized .verticalDeck p) ∧ g.fromNormalized .verticalInv (verticalFoldingMap p) = g.normalizedVerticalFoldingMap (g.fromNormalized .verticalInv p)
  fromNormalized_horizontalNegFoldingMap_of_le_norm : ∀ p : ComplexTwoSpace, p.1 ≠ 0 → cutoffRadius⁻¹ ≤ ‖p.2‖ → g.fromNormalized .horizontalNeg (horizontalNegFoldingMap p) =
    (-g.expNegDepth ^ 2 * conj (g.fromNormalized .horizontalNeg p).2 / conj (g.fromNormalized .horizontalNeg p).1, -(conj (g.fromNormalized .horizontalNeg p).2)⁻¹)
  fromNormalized_horizontalNeg_of_norm_sub_one_le : ∀ p : ComplexTwoSpace, ‖p.2 - 1‖ ≤ cutoffRadius / 2 → g.fromNormalized .horizontalNeg p = (p.1 * g.expNegDepth * localCoordAtOne p.2, p.2)
  fromNormalized_horizontalDeck_of_norm_sub_one_le : ∀ p : ComplexTwoSpace, ‖p.2 - 1‖ ≤ cutoffRadius → g.fromNormalized .horizontalDeck p = (-(p.1 * g.expNegDepth ^ 3 / localCoordAtOne p.2), p.2)

structure NormalizedTubeChartProperties : Prop where
  isOpen_normalizedTubeDomain : ∀ D, IsOpen (g.normalizedTubeDomain D)
  mapsTo_normalizedTubeChart : ∀ D, MapsTo (g.normalizedTubeChart D) (g.normalizedTubeDomain D) genericLocus
  injOn_normalizedTubeChart : ∀ D, InjOn (g.normalizedTubeChart D) (g.normalizedTubeDomain D)
  isSmoothLocalDiffeomorphAt_normalizedTubeChart : ∀ D, ∀ p ∈ g.normalizedTubeDomain D, IsSmoothLocalDiffeomorphAt (g.normalizedTubeChart D) p
  image_normalizedTubeChart : ∀ D, g.normalizedTubeChart D '' g.normalizedTubeDomain D = tube g.params D
  truncLogRadius_normalizedTubeChart : ∀ D m, ∀ p ∈ g.normalizedTubeDomain D, g.truncLogRadius D m (g.normalizedTubeChart D p) = min (g.scaledLogNorm p.1) m
  truncLogRadius_of_not_mem_tube : ∀ D m u, u ∉ tube g.params D → g.truncLogRadius D m u = m
  isOpen_image_normalizedTubeChart : ∀ D (W : Set ComplexTwoSpace), IsOpen W → W ⊆ g.normalizedTubeDomain D → IsOpen (g.normalizedTubeChart D '' W)
  isOpen_tubeStrip : ∀ D m, IsOpen (g.tubeStrip D m)
  eq_of_neighborOffset_lt : ∀ D i j w, w ≠ 0 → w ≠ 1 → g.neighborOffset D i w < 100 → g.neighborOffset D j w < 100 → i = j

structure TubeNeighborProperties : Prop where
  mem_normalizedTubeDomain_of_bounds : ∀ D (p : ComplexTwoSpace), p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → |g.scaledLogNorm p.1| < 50 → (∀ j, -100 < g.neighborOffset D j p.2) →
    p ∈ g.normalizedTubeDomain D
  exists_normalizedTubeChart_neighbor_eq : ∀ D j, ∀ p ∈ g.normalizedTubeDomain D, g.neighborOffset D j p.2 < 100 →
    ∃ p' ∈ g.normalizedTubeDomain (neighbor D j), g.normalizedTubeChart (neighbor D j) p' = g.normalizedTubeChart D p
  neighbor_of_normalizedTubeChart_eq : ∀ D D', D ≠ D' → ∀ p ∈ g.normalizedTubeDomain D, ∀ p' ∈ g.normalizedTubeDomain D', g.normalizedTubeChart D p = g.normalizedTubeChart D' p' →
    ∃ j, D' = neighbor D j ∧ g.scaledLogNorm p'.1 = neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) ∧
      ∀ i κ, g.InSector i (g.normalizedTubeChart D p) κ → κ.1 ≠ 0 ∧ κ.2 ≠ 0 ∧
        (g.scaledLogNorm κ.1, g.scaledLogNorm κ.2) = logCellCoords D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)
  eq_or_eq_or_eq_of_mem_tube : ∀ D D' D'' u, u ∈ tube g.params D → u ∈ tube g.params D' → u ∈ tube g.params D'' → D = D' ∨ D = D'' ∨ D' = D''

structure MiddleDomainProperties : Prop where
  mem_middleDomain_iff_mem_tubeStrip : ∀ D (p : ComplexTwoSpace), g.scaledLogNorm p.1 < 50 → (p ∈ g.normalizedTubeDomain D ∧ g.normalizedTubeChart D p ∈ g.middleDomain ↔ p ∈ g.tubeStrip D 50)
  lt_scaledLogNorm_of_le_relativeNormalSize : ∀ D, ∀ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p ∈ g.setOfLogRadiusGe (-50) → Real.exp (-g.depth / 100) ≤ relativeNormalSize g.params D (g.fromNormalized D p) →
    50 < g.scaledLogNorm p.1
structure TopologicalProperties : Prop where
  isOpen_pieceDomain : ∀ i, IsOpen (g.pieceDomain i)
  continuousOn_truncLogRadius : ∀ D m, m ≤ 50 → ContinuousOn (g.truncLogRadius D m) (g.setOfLogRadiusGe (-50))
  isCompact_setOfLogRadiusGe : ∀ t, -50 ≤ t → t ≤ 50 → IsCompact (g.setOfLogRadiusGe t)

def IsStripGluingMap (D D' : TubeFace) (W : ComplexTwoSpace → ComplexTwoSpace) : Prop :=
  BijOn W (g.tubeStrip D 1) (g.tubeStrip D' 1) ∧ ∀ p ∈ g.tubeStrip D 1, g.scaledLogNorm (W p).1 = -g.scaledLogNorm p.1 ∧ IsSmoothLocalDiffeomorphAt W p
end GluingData

def ParameterBoundsHold : Prop := ∀ g : GluingData, g.IsAdmissible → g.CutoffProfileProperties
def NormalizationPropertiesHold : Prop := ∀ g : GluingData, g.IsAdmissible → g.FromNormalizedProperties
def TubeStripPropertiesHold : Prop := ∀ g : GluingData, g.IsAdmissible → g.NormalizedTubeChartProperties
def NeighborPropertiesHold : Prop := ∀ g : GluingData, g.IsAdmissible → g.TubeNeighborProperties
def MiddleDomainPropertiesHold : Prop := ∀ g : GluingData, g.IsAdmissible → g.MiddleDomainProperties
def TopologicalPropertiesHold : Prop := ∀ g : GluingData, g.IsAdmissible → g.TopologicalProperties
def GluingMapsAreStripGluingMaps : Prop := ∀ g : GluingData, g.IsAdmissible → g.IsStripGluingMap .horizontal .horizontalNegDeck horizontalGluingMap ∧ g.IsStripGluingMap .verticalInvDeck .vertical verticalGluingMap
def FoldingMapsAreInvolutions : Prop := ∀ g : GluingData, g.IsAdmissible → g.IsStripGluingMap .verticalDeck .verticalDeck verticalFoldingMap ∧ g.IsStripGluingMap .verticalInv .verticalInv verticalFoldingMap ∧
  g.IsStripGluingMap .horizontalNeg .horizontalNeg horizontalNegFoldingMap ∧ (∀ p, verticalFoldingMap (verticalFoldingMap p) = p) ∧ (∀ p, horizontalNegFoldingMap (horizontalNegFoldingMap p) = p) ∧ ∀ p, horizontalGluingMap (horizontalGluingMap p) = p
def HorizontalDeckFoldRelProperties : Prop := ∀ g : GluingData, g.IsAdmissible →
  (∀ p p', p.1 ≠ 0 → g.HorizontalDeckFoldRel p p' → g.HorizontalDeckFoldRel p' p ∧ g.scaledLogNorm p'.1 = -g.scaledLogNorm p.1 ∧ g.HorizontalDeckFoldRel (g.horizontalDeckPeriodMap p) p' ∧ g.HorizontalDeckFoldRel p (g.horizontalDeckPeriodMap p')) ∧
  (∀ p ∈ g.tubeStrip .horizontalDeck 1, ∃ p' ∈ g.tubeStrip .horizontalDeck 1, g.HorizontalDeckFoldRel p p') ∧
  (∀ p, ∀ p' ∈ g.tubeStrip .horizontalDeck 1, ∀ p'' ∈ g.tubeStrip .horizontalDeck 1, g.HorizontalDeckFoldRel p p' → g.HorizontalDeckFoldRel p p'' →
    p'' = p' ∨ p'' = g.horizontalDeckPeriodMap p' ∨ p' = g.horizontalDeckPeriodMap p'') ∧
  (∀ p p', p.1 ≠ 0 → g.HorizontalDeckFoldRel p p' →
    ∃ φ : ComplexTwoSpace → ComplexTwoSpace, IsSmoothLocalDiffeomorphAt φ p ∧ φ p = p' ∧ ∀ᶠ u in 𝓝 p, g.HorizontalDeckFoldRel u (φ u)) ∧
  (∀ p ∈ g.tubeStrip .horizontalDeck 1, ∀ p' ∈ g.tubeStrip .horizontalDeck 1, g.HorizontalDeckFoldRel p p' → ‖p.2 - 1‖ < 1 / 4 → p' = horizontalNegFoldingMap p)
def TubeChartsCompatibleAtCrossings : Prop := ∀ g : GluingData, g.IsAdmissible →
  (∀ p ∈ g.tubeStrip .horizontal 1, ∀ p' ∈ g.normalizedTubeDomain .verticalDeck, g.normalizedTubeChart .horizontal p = g.normalizedTubeChart .verticalDeck p' → g.scaledLogNorm p'.1 < 50 →
    ∃ r ∈ g.normalizedTubeDomain .verticalInv, g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p) = g.normalizedTubeChart .verticalInv r ∧ r.1 = conj p'.1 ∧
      transitionAtInfinity r.2 = -g.expNegDepth ^ 2 / conj (transitionAtInfinity p'.2)) ∧
  (∀ p ∈ g.tubeStrip .horizontal 1, ∀ p' ∈ g.normalizedTubeDomain .horizontalDeck, g.normalizedTubeChart .horizontal p = g.normalizedTubeChart .horizontalDeck p' → g.scaledLogNorm p'.1 < 50 →
    ∃ r ∈ g.normalizedTubeDomain .horizontalNeg, g.normalizedTubeChart .horizontalNegDeck (horizontalGluingMap p) = g.normalizedTubeChart .horizontalNeg r ∧ r.1 = conj p'.1 ∧
      localCoordAtOne r.2 = -g.expNegDepth ^ 2 / conj (localCoordAtOne p'.2)) ∧
  (∀ p ∈ g.tubeStrip .verticalInvDeck 1, ∀ p' ∈ g.normalizedTubeDomain .horizontalDeck, g.normalizedTubeChart .verticalInvDeck p = g.normalizedTubeChart .horizontalDeck p' →
    g.horizontalDeckPeriodMap p' ∈ g.normalizedTubeDomain .horizontalDeck ∧ g.normalizedTubeChart .vertical (verticalGluingMap p) = g.normalizedTubeChart .horizontalDeck (g.horizontalDeckPeriodMap p'))
def FoldGluingRespectsRelAfterWalls : Prop := ∀ g : GluingData, g.IsAdmissible →
  ∀ a a' b b', g.FoldGluing a b → g.FoldGluing a' b' → g.RelAfterWalls a a' → g.RelAfterWalls b b'
def SectorGluingInvariant : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ a a' b, (g.PairGluingSymm a a' ∨ g.FoldGluing a a') → g.SectorGluing a b → g.SectorGluing a' b
def SectorGluingInjective : Prop := ∀ g : GluingData, g.IsAdmissible →
  (∀ a a' b, g.SectorGluing a b → g.SectorGluing a' b → g.RelAfterFolds a a') ∧ ∀ a b b', g.SectorGluing a b → g.SectorGluing a b' → b = b'
def SectorGluingSurjective : Prop := ∀ g : GluingData, g.IsAdmissible →
  ∀ b : LabeledPiece × ComplexTwoSpace, b.1.1 ≠ .middle → b.2 ∈ g.endDomain → 30 < g.scaledLogNormRadius b.2 → ∃ a, g.SectorGluing a b ∧ a.2 ∈ g.setOfLogRadiusGe 0
def SectorGluingIsLocalGraph : Prop := ∀ g : GluingData, g.IsAdmissible → IsLocallyDiffeomorphGraph g.SectorGluing ∧ IsLocallyDiffeomorphGraph g.SectorGluingSymm
def PairGluingIsFolding : Prop := ∀ g : GluingData, g.IsAdmissible → IsFoldingInvolution g.pieceDomain (IdentityRel g.pieceDomain) g.PairGluingSymm g.pairGluingCutoff
def FoldGluingIsFolding : Prop := ∀ g : GluingData, g.IsAdmissible → IsFoldingInvolution g.pieceDomain g.RelAfterWalls g.FoldGluing g.foldCutoff
def SectorGluingSymmIsFolding : Prop := ∀ g : GluingData, g.IsAdmissible → IsFoldingInvolution g.pieceDomain g.RelAfterFolds g.SectorGluingSymm g.sectorCutoff
def GluingData.middlePieceAwayFromCorners (g : GluingData) : Set ComplexTwoSpace := {u ∈ g.setOfLogRadiusGe 0 | ∀ i κ, g.InSector i u κ → 35 ≤ g.scaledLogNormRadius κ}
def GluingData.compactPiece (g : GluingData) : LabeledPiece → Set ComplexTwoSpace
  | (.middle, _) => g.middlePieceAwayFromCorners
  | _ => {κ | κ.1 ≠ 0 ∧ κ.2 ≠ 0 ∧ g.scaledLogNormRadius κ ≤ 35}
def CompactPiecesSaturate : Prop := ∀ g : GluingData, g.IsAdmissible → (∀ i, IsCompact (g.compactPiece i) ∧ g.compactPiece i ⊆ g.pieceDomain i) ∧
  ∀ i, ∀ u ∈ g.pieceDomain i, ∃ j, ∃ v ∈ g.compactPiece j, g.RelAfterSectors (i, u) (j, v)
def ExistsQuotientManifoldWithInvolution : Prop := ∀ g : GluingData, g.IsAdmissible → IsEtaleEquivalence g.pieceDomain g.RelAfterSectors ∧
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace RealFourSpace X) (_ : ClosedFourManifold X)
    (_ : SecondCountableTopology X) (e : LabeledPiece → ComplexTwoSpace → X) (τ : X → X), IsQuotientPresentation g.pieceDomain g.RelAfterSectors e ∧
    ContMDiff (𝓡 4) (𝓡 4) ∞ τ ∧ ∀ i, ∀ u ∈ g.pieceDomain i, τ (e i u) = e (swapLabel i) u
def TwistFunctionsNonempty : Prop := Nonempty TwistFunctions

end MonopoleEquations.BubbleGluing
