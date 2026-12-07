import FourManifoldQuotient.RankSumHomology.AlternatingRankSumStatements
import FourManifoldQuotient.CellHolonomy.FourSphereRecognitionHypotheses
import MonopoleEquations.QuotientGluingModel.CoverCoordinatesAndCollar
open scoped Manifold ContDiff Topology ContinuousMap
open Set Metric FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

def endSlope : TubeFace → Fin 3 → ℝ
  | .vertical | .verticalDeck | .verticalInv => ![1 / 4, 0, 1 / 4] | .verticalInvDeck => ![0, 1 / 4, 1 / 4]
  | .horizontal | .horizontalNegDeck => ![0, 1, 0] | .horizontalDeck => ![0, 0, 1] | .horizontalNeg => ![1, 1, 0]

def GluingData.truncatedHeight (g : GluingData) (D : TubeFace) (p : ComplexTwoSpace) : ℝ := g.scaledLogNorm p.1 + ∑ j, endSlope D j * max 0 (-500 - g.neighborOffset D j p.2)

open Classical in
def GluingData.cappedTubeHeight (g : GluingData) (D : TubeFace) (u : ComplexTwoSpace) : ℝ :=
  if h : ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u then min (g.truncatedHeight D h.choose) 2 else 2

open Classical in
def GluingData.fibrePush (g : GluingData) (D : TubeFace) (a s : ℝ) (u : ComplexTwoSpace) : ComplexTwoSpace :=
  if h : ∃ p ∈ g.normalizedTubeDomain D, g.normalizedTubeChart D p = u then
    g.normalizedTubeChart D (h.choose.1 * (Real.exp (g.heightUnit * (s * max 0 (a - g.truncatedHeight D h.choose))) : ℝ), h.choose.2) else u

structure GluingData.FibrePushProperties (g : GluingData) : Prop where
  mem_normalizedTubeDomain_of_height_le : ∀ (D : TubeFace) (p : ComplexTwoSpace), p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → g.truncatedHeight D p ≤ 2 → p ∈ g.normalizedTubeDomain D
  continuousOn_push : ∀ D, ContinuousOn (fun z : ℝ × ℝ × ComplexTwoSpace => g.fibrePush D z.1 z.2.1 z.2.2) (Iic 1 ×ˢ Icc 0 1 ×ˢ genericLocus)
  push_mem_genericLocus : ∀ D a s u, a ≤ 1 → s ∈ Icc (0 : ℝ) 1 → u ∈ genericLocus → g.fibrePush D a s u ∈ genericLocus
  push_eq_self_of_eq_zero_or_le : ∀ D a s u, a ≤ 1 → (s = 0 ∨ a ≤ g.cappedTubeHeight D u) → g.fibrePush D a s u = u
  push_level_spec : ∀ D a s u, a ≤ 1 → s ∈ Icc (0 : ℝ) 1 → u ∈ genericLocus →
    g.cappedTubeHeight D (g.fibrePush D a s u) = g.cappedTubeHeight D u + s * max 0 (a - g.cappedTubeHeight D u)

structure GluingData.PushMonotone (g : GluingData) : Prop where
  rhoT_le_rhoT_push_of_ne : ∀ D D' a s u, D ≠ D' → a ≤ 1 → s ∈ Icc (0 : ℝ) 1 → u ∈ genericLocus → ¬ (D = .horizontalNegDeck ∧ D' = .horizontalNeg) →
    g.cappedTubeHeight D' u ≤ g.cappedTubeHeight D' (g.fibrePush D a s u)
  rhoT_horizontalNeg_push_horizontalNegDeck_ge : ∀ a s u, a ≤ 1 → s ∈ Icc (0 : ℝ) 1 → u ∈ genericLocus →
    g.cappedTubeHeight .horizontalNeg u - max 0 (a - g.cappedTubeHeight .horizontalNegDeck u) ≤ g.cappedTubeHeight .horizontalNeg (g.fibrePush .horizontalNegDeck a s u)
  forall_le_rhoT_iff_mem_setOfLogRadiusGe : ∀ t, -1 ≤ t → t ≤ 1 → ∀ u ∈ genericLocus, ((∀ D, t ≤ g.cappedTubeHeight D u) ↔ u ∈ g.setOfLogRadiusGe t) ∧
    ((∀ D, t < g.cappedTubeHeight D u) ↔ ∀ D, t < g.truncLogRadius D 2 u)

def AdmissiblePushProperties : Prop := ∀ g : GluingData, g.IsAdmissible → g.FibrePushProperties
def AdmissiblePushMonotone : Prop := ∀ g : GluingData, g.IsAdmissible → g.PushMonotone

def isTorusEnd : TubeFace → Fin 3 → Bool
  | .vertical | .verticalDeck | .verticalInv => ![false, true, false] | .verticalInvDeck => ![true, false, false]
  | .horizontal | .horizontalNegDeck => ![true, false, true] | .horizontalDeck => ![true, true, true] | .horizontalNeg => ![false, false, true]

def GluingData.radialRegion (g : GluingData) (D : TubeFace) (I : Set ℝ) (Q : Fin 3 → Set (ℝ × ℝ)) : Set ComplexTwoSpace :=
  {p ∈ g.normalizedTubeDomain D | g.scaledLogNorm p.1 ∈ I ∧ ∀ j, (g.scaledLogNorm p.1, g.neighborOffset D j p.2) ∈ Q j}

def RadialRegionFiniteHomology : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ (D : TubeFace) (I : Set ℝ) (Q : Fin 3 → Set (ℝ × ℝ)),
  IsOpen I → Convex ℝ I → I ⊆ Ioo (-50) 50 → (∀ j, IsOpen (Q j)) → (∀ j, ∀ z ∈ Q j, -100 < z.2) →
  (∀ j, ∀ ρ ∈ I, ∀ r, 80 ≤ r → (ρ, r) ∈ Q j) → (∀ j, HasFiniteHomology ↥(Q j ∩ I ×ˢ Iio 90)) →
  IsRotationInvariant (g.radialRegion D I Q) ∧ IsOpen (g.radialRegion D I Q) ∧ HasFiniteHomology ↥(g.radialRegion D I Q)

def neckConditions (D : TubeFace) (j : Fin 3) : Set (ℝ × ℝ) :=
  {z | 0 < neighborLogRadius D j z.1 z.2 ∧ -100 < z.2 ∧ (isTorusEnd D j = false → 35 < ‖logCellCoords D j z.1 z.2‖)}

def GluingData.neckRegion (g : GluingData) (D : TubeFace) : Set ComplexTwoSpace := g.radialRegion D (Ioo (-1) 1) (neckConditions D)

def GluingData.torusEndNeighborhood (g : GluingData) (D : TubeFace) (j : Fin 3) : Set ComplexTwoSpace :=
  {p ∈ g.normalizedTubeDomain D | |g.scaledLogNorm p.1| < 1 ∧ |neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)| < 1}

def NeckFiniteHomology : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ D : TubeFace,
  (IsRotationInvariant (g.neckRegion D) ∧ IsOpen (g.neckRegion D) ∧ g.neckRegion D ⊆ g.tubeStrip D 1 ∧
    HasFiniteHomology ↥(g.neckRegion D \ {p | g.scaledLogNorm p.1 = 0})) ∧
  ∀ j, isTorusEnd D j = true → IsRotationInvariant (g.torusEndNeighborhood D j) ∧ IsOpen (g.torusEndNeighborhood D j) ∧ g.torusEndNeighborhood D j ⊆ g.tubeStrip D 1 ∧
    HasFiniteHomology ↥(g.torusEndNeighborhood D j \ {p | g.scaledLogNorm p.1 = 0 ∧ g.neighborOffset D j p.2 = 0})

def GluingData.positiveLogRadiusLocus (g : GluingData) : Set ComplexTwoSpace := {u ∈ genericLocus | ∀ D, 0 < g.truncLogRadius D 1 u}
def PositiveLocusAlternatingRankSum : Prop := ∀ g : GluingData, g.IsAdmissible → HasAlternatingRankSum ↥g.positiveLogRadiusLocus 2
def GluingData.positiveCutoffLocus (g : GluingData) : Set ComplexTwoSpace := {u ∈ g.middleDomain | 0 < g.pairGluingCutoff ((.middle, true), u) ∧ 0 < g.foldCutoff ((.middle, true), u) ∧
  0 < g.sectorCutoff ((.middle, true), u)}
def PositiveCutoffLocusAlternatingRankSum : Prop := ∀ g : GluingData, g.IsAdmissible → HasFiniteHomology ↥g.positiveCutoffLocus → HasAlternatingRankSum ↥g.positiveCutoffLocus 2
def GluingData.IsMiddlePoint (g : GluingData) (a : LabeledPiece × ComplexTwoSpace) : Prop := a.1.1 = .middle ∧ a.2 ∈ g.middleDomain
def GluingData.horizontalMinLogRadius (g : GluingData) (u : ComplexTwoSpace) : ℝ := min (g.truncLogRadius .horizontal 1 u) (g.truncLogRadius .horizontalNegDeck 1 u)
def GluingData.verticalMinLogRadius (g : GluingData) (u : ComplexTwoSpace) : ℝ := min (g.truncLogRadius .verticalInvDeck 1 u) (g.truncLogRadius .vertical 1 u)

structure GluingData.RelClassDescription (g : GluingData) : Prop where
  relAfterSectors_iff_relAfterFolds : ∀ a b, g.IsMiddlePoint a → g.IsMiddlePoint b → (g.RelAfterSectors a b ↔ g.RelAfterFolds a b)
  isMiddlePoint_of_relAfterFolds : ∀ a b, g.IsMiddlePoint a → g.RelAfterFolds a b → g.IsMiddlePoint b
  relAfterWalls_iff : ∀ a b, g.RelAfterWalls a b ↔ (a.2 ∈ g.pieceDomain a.1 ∧ a = b) ∨ g.PairGluingSymm a b
  cutoffs_eq_of_relAfterFolds : ∀ a b, g.IsMiddlePoint a → g.RelAfterFolds a b →
    |g.horizontalMinLogRadius a.2| = |g.horizontalMinLogRadius b.2| ∧ |g.foldCutoff a| = |g.foldCutoff b| ∧ g.sectorCutoff a = g.sectorCutoff b
  horizontalMinLogRadius_eq_of_foldGluing : ∀ a b, g.FoldGluing a b → g.horizontalMinLogRadius a.2 = g.horizontalMinLogRadius b.2
  horizontalMinLogRadius_eq_one_or_verticalMinLogRadius_eq_one : ∀ u ∈ g.middleDomain, g.horizontalMinLogRadius u = 1 ∨ g.verticalMinLogRadius u = 1
  exists_relAfterFolds_cutoff_nonneg : ∀ a, g.IsMiddlePoint a → ∃ b, g.RelAfterFolds a b ∧ 0 ≤ g.pairGluingCutoff b ∧ 0 ≤ g.foldCutoff b
  relAfterWalls_of_relAfterFolds_of_foldCutoff_pos : ∀ a b, g.RelAfterFolds a b → 0 < g.foldCutoff a → 0 < g.foldCutoff b → g.RelAfterWalls a b
  eq_of_relAfterWalls_of_pairGluingCutoff_pos : ∀ a b, g.RelAfterWalls a b → 0 < g.pairGluingCutoff a → 0 < g.pairGluingCutoff b → a = b
  continuousOn_sectorCutoff : ∀ b, ContinuousOn (fun u => g.sectorCutoff ((.middle, b), u)) g.middleDomain
  sectorCutoff_tubeChart_pos_iff : ∀ b D, ∀ p ∈ g.tubeStrip D 1, (0 < g.sectorCutoff ((.middle, b), g.normalizedTubeChart D p) ↔
    ∀ j, isTorusEnd D j = false → 35 < ‖logCellCoords D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)‖)

def AdmissibleRelClassDescription : Prop := ∀ g : GluingData, g.IsAdmissible → g.RelClassDescription

section
variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]

def QuotientModel.middleImageOf (M : QuotientModel g C X) (Cn : LabeledPiece × ComplexTwoSpace → Prop) : Set X :=
  {x | ∃ a, g.IsMiddlePoint a ∧ 0 < g.sectorCutoff a ∧ Cn a ∧ M.pieceMap a.1 a.2 = x}
def QuotientModel.middleImage (M : QuotientModel g C X) : Set X := M.middleImageOf fun _ => True
def QuotientModel.middleImageOffFoldAxis (M : QuotientModel g C X) : Set X := M.middleImageOf fun a => ¬ (g.horizontalMinLogRadius a.2 = 0 ∧ g.foldCutoff a = 0)
def QuotientModel.foldCutoffPosImage (M : QuotientModel g C X) : Set X := M.middleImageOf fun a => 0 < g.foldCutoff a
def QuotientModel.foldPairCutoffPosImage (M : QuotientModel g C X) : Set X := M.middleImageOf fun a => 0 < g.foldCutoff a ∧ 0 < g.pairGluingCutoff a
end

def TransferUnivToOuterImage : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ (C : FixedCurveCollar g) (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X]
  [ClosedFourManifold X] (M : QuotientModel g C X), TransfersFiniteHomologyAndRankSum univ M.middleImage
def TransferOuterImageToRestricted : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ (C : FixedCurveCollar g) (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X]
  [ClosedFourManifold X] (M : QuotientModel g C X), TransfersFiniteHomologyAndRankSum M.middleImage M.middleImageOffFoldAxis
def TransferToFoldCutoffPosImage : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ (C : FixedCurveCollar g) (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X]
  [ClosedFourManifold X] (M : QuotientModel g C X), TransfersFiniteHomologyAndRankSum M.middleImageOffFoldAxis M.foldCutoffPosImage
def TransferToFoldPairCutoffPosImage : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ (C : FixedCurveCollar g) (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X]
  [ClosedFourManifold X] (M : QuotientModel g C X), TransfersFiniteHomologyAndRankSum M.foldCutoffPosImage M.foldPairCutoffPosImage
def FoldPairImageRankSumDouble : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ (C : FixedCurveCollar g) (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X]
  [ClosedFourManifold X] (M : QuotientModel g C X),
  HasFiniteHomology ↥M.foldPairCutoffPosImage → HasFiniteHomology ↥g.positiveCutoffLocus ∧ ∀ c, HasAlternatingRankSum ↥g.positiveCutoffLocus c → HasAlternatingRankSum ↥M.foldPairCutoffPosImage (2 * c)
def AlternatingRankSumFour : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ (C : FixedCurveCollar g) (X : Type) [TopologicalSpace X]
  [ChartedSpace RealFourSpace X] [ClosedFourManifold X] (_ : QuotientModel g C X), HasAlternatingRankSum X 4

def ExistsFillingHomotopyFourSphere : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ C : FixedCurveCollar g,
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace RealFourSpace X) (_ : ClosedFourManifold X) (M : QuotientModel g C X),
    ∀ A : Matrix (Fin 2) (Fin 2) ℤ, (A.det = 1 ∨ A.det = -1) →
      (A 1 1 + 4 * A 0 1 = 1 ∨ A 1 1 + 4 * A 0 1 = -1) →
      ∃ (Sg : Type) (_ : TopologicalSpace Sg) (_ : ChartedSpace RealFourSpace Sg) (_ : ClosedFourManifold Sg)
        (_ : SecondCountableTopology Sg), Nonempty (QuotientFilling M.tubularInvolution A Sg) ∧ Nonempty (Sg ≃ₕ FourSphere)

end MonopoleEquations.BubbleGluing
