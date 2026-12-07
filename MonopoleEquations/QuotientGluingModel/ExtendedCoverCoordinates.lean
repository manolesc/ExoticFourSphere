import MonopoleEquations.QuotientGluingModel.CoverCoordinatesAndCollar
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

def MemMiddleDomainIffTubeCoords : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ D, ∀ p ∈ g.normalizedTubeDomain D, (g.normalizedTubeChart D p ∈ g.middleDomain ↔ -1 < g.scaledLogNorm p.1 ∧
  ∀ j, -1 < neighborLogRadius D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2) ∧ 30 < ‖logCellCoords D j (g.scaledLogNorm p.1) (g.neighborOffset D j p.2)‖)

namespace GluingData
variable (g : GluingData)
def HasExtendedCoverCoords (y : ComplexTwoSpace) (a : LabeledPiece × ComplexTwoSpace) : Prop := a.2 ∈ g.middleDomain ∧
  ((a.1 = (.middle, true) ∧ ∃ p ∈ g.normalizedTubeDomain .horizontalDeck, ∃ j : ℤ, g.normalizedTubeChart .horizontalDeck p = a.2 ∧ p.2 = exp (y.2 - j * g.depth) ∧
    y.1 = p.1 * exp (π * g.twists.areaTwist (g.areaCoord (logNorm p.2)) * I)) ∨
  (a.1 = (.middle, false) ∧ ∃ p ∈ g.normalizedTubeDomain .horizontalNeg, ∃ j k : ℤ, g.normalizedTubeChart .horizontalNeg p = a.2 ∧ ‖y.2 - g.torusLattice j k‖ < 1 ∧
    p.2 = g.horizontalNegBaseCoord (localCoordAtOne (exp (y.2 - g.torusLattice j k))) ∧ y.1 = conj p.1))
def extendedCoverDomain : Set ComplexTwoSpace := {y | ∃ a, g.HasExtendedCoverCoords y a}

structure ExtendedCoverCoordsProperties : Prop where
  of_hasCoverCoords : ∀ y a, g.HasCoverCoords y a → g.HasExtendedCoverCoords y a
  hasCoverCoords_of_scaledLogNorm_lt_one : ∀ y a, g.HasExtendedCoverCoords y a → g.scaledLogNorm y.1 < 1 → g.HasCoverCoords y a
  fst_ne_zero_and_neg_one_lt_scaledLogNorm : ∀ y a, g.HasExtendedCoverCoords y a → y.1 ≠ 0 ∧ -1 < g.scaledLogNorm y.1
  add_torusLattice : ∀ y a j k, g.HasExtendedCoverCoords y a → g.HasExtendedCoverCoords (y.1, y.2 + g.torusLattice j k) a
  pieces_related : ∀ y a a', g.HasExtendedCoverCoords y a → g.HasExtendedCoverCoords y a' → g.RelAfterWalls a a'
  exists_of_mem_middleDomain : (∀ p ∈ g.normalizedTubeDomain .horizontalDeck, g.normalizedTubeChart .horizontalDeck p ∈ g.middleDomain → ∃ y, g.HasExtendedCoverCoords y ((.middle, true), g.normalizedTubeChart .horizontalDeck p)) ∧
    ∀ p ∈ g.normalizedTubeDomain .horizontalNeg, g.normalizedTubeChart .horizontalNeg p ∈ g.middleDomain → ∃ y, g.HasExtendedCoverCoords y ((.middle, false), g.normalizedTubeChart .horizontalNeg p)
  mem_extendedCoverDomain_of_bounds : ∀ y : ComplexTwoSpace, y.1 ≠ 0 → -1 < g.scaledLogNorm y.1 → y.2 ∈ g.cuspComplement →
    (∀ j : ℤ, |y.2.re - j * g.depth| ≤ g.depth / 2 → -1 < g.neighborOffset .horizontalDeck 2 (exp (y.2 - j * g.depth)) →
      relativeNormalSize g.params .horizontalDeck (g.fromNormalized .horizontalDeck (y.1, exp (y.2 - j * g.depth))) < tubeRadius g.params) →
    (∀ j k : ℤ, ‖y.2 - g.torusLattice j k‖ < 1 → g.neighborOffset .horizontalDeck 2 (exp (y.2 - g.torusLattice j k)) ≤ -1 ∨ y.2 = g.torusLattice j k →
      relativeNormalSize g.params .horizontalNeg (g.fromNormalized .horizontalNeg (y.1, g.horizontalNegBaseCoord (localCoordAtOne (exp (y.2 - g.torusLattice j k))))) < tubeRadius g.params) →
    y ∈ g.extendedCoverDomain
  exists_localDiffeomorph : ∀ y a, g.HasExtendedCoverCoords y a →
    ∃ φ : ComplexTwoSpace → ComplexTwoSpace, IsSmoothLocalDiffeomorphAt φ y ∧ φ y = a.2 ∧ ∀ᶠ y' in 𝓝 y, g.HasExtendedCoverCoords y' (a.1, φ y')
end GluingData
def ExtendedCoverCoordsPropertiesHold : Prop := ∀ g : GluingData, g.IsAdmissible → g.ExtendedCoverCoordsProperties

variable {g : GluingData} {C : FixedCurveCollar g} {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
open Classical in
def QuotientModel.extendedCoverMap (M : QuotientModel g C X) (y : ComplexTwoSpace) : X :=
  if h : ∃ a, g.HasExtendedCoverCoords y a then M.pieceMap h.choose.1 h.choose.2 else M.pieceMap (.middle, true) y
def ExtendedCoverMapProperties : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ (C : FixedCurveCollar g) (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X]
  [ClosedFourManifold X] (M : QuotientModel g C X), IsOpen g.extendedCoverDomain ∧ (∀ y a, g.HasExtendedCoverCoords y a → M.extendedCoverMap y = M.pieceMap a.1 a.2) ∧
  (∀ y ∈ g.extendedCoverDomain, IsLocalDiffeomorphAt modelComplexTwoSpace (𝓡 4) ∞ M.extendedCoverMap y) ∧
  (∀ y ∈ g.extendedCoverDomain, ∀ y' ∈ g.extendedCoverDomain, (M.extendedCoverMap y = M.extendedCoverMap y' ↔ y'.1 = y.1 ∧ ∃ j k, y'.2 = y.2 + g.torusLattice j k) ∧
    (M.tubularInvolution.involution (M.extendedCoverMap y) = M.extendedCoverMap y' ↔
      |g.scaledLogNorm y.1| < 1 ∧ y'.1 = (conj y.1)⁻¹ ∧ ∃ j k, g.IsReflection y.2 (y'.2 + g.torusLattice j k))) ∧
  ∀ t₁ θ z, ‖z‖ < 1 → C.coverCoords t₁ θ z ∈ g.extendedCoverDomain ∧ M.tubularInvolution.tube ((t₁, Circle.exp θ), z) = M.extendedCoverMap (C.coverCoords t₁ θ z)

def simplyConnectedFillingMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, 3]

end MonopoleEquations.BubbleGluing
