import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace GluingData
variable (g : GluingData)
def horizontalNegBaseCoord (ζ : ℂ) : ℂ := (2 * conj ζ - g.expNegDepth ^ 2) / (2 * conj ζ + g.expNegDepth ^ 2)
def torusLattice (j k : ℤ) : ℂ := j * g.depth + k * (2 * π * I)
def HasCoverCoords (y : ComplexTwoSpace) (a : LabeledPiece × ComplexTwoSpace) : Prop :=
  (a.1 = (.middle, true) ∧ ∃ p ∈ g.tubeStrip .horizontalDeck 1, ∃ j : ℤ, g.normalizedTubeChart .horizontalDeck p = a.2 ∧ p.2 = exp (y.2 - j * g.depth) ∧
    y.1 = p.1 * exp (π * g.twists.areaTwist (g.areaCoord (logNorm p.2)) * I)) ∨
  (a.1 = (.middle, false) ∧ ∃ p ∈ g.tubeStrip .horizontalNeg 1, ∃ j k : ℤ, g.normalizedTubeChart .horizontalNeg p = a.2 ∧ ‖y.2 - g.torusLattice j k‖ < 1 ∧
    p.2 = g.horizontalNegBaseCoord (localCoordAtOne (exp (y.2 - g.torusLattice j k))) ∧ y.1 = conj p.1)
def IsReflection (z z' : ℂ) : Prop := z'.im = z.im ∧ g.areaCoord z'.re = -g.areaCoord z.re - g.twists.angularTwist z.im
def cuspComplement : Set ℂ := {z | ∀ j k : ℤ, ‖z - g.torusLattice j k‖ < 1 →
  2 * localCoordAtOne (exp (z - g.torusLattice j k)) ≠ g.expNegDepth ^ 2 ∧ 2 * localCoordAtOne (exp (z - g.torusLattice j k)) ≠ -g.expNegDepth ^ 2 ∧
  |g.scaledLogNorm (g.horizontalNegBaseCoord (localCoordAtOne (exp (z - g.torusLattice j k))))| < 250}

structure CoverCoordsProperties : Prop where
  mem_middleDomain : ∀ y a, g.HasCoverCoords y a → a.2 ∈ g.middleDomain ∧ y.1 ≠ 0 ∧ |g.scaledLogNorm y.1| < 1
  exists_of_mem_cuspComplement : ∀ y : ComplexTwoSpace, y.1 ≠ 0 → |g.scaledLogNorm y.1| < 1 → y.2 ∈ g.cuspComplement → ∃ a, g.HasCoverCoords y a
  add_torusLattice : ∀ y a j k, g.HasCoverCoords y a → g.HasCoverCoords (y.1, y.2 + g.torusLattice j k) a
  relAfterWalls : ∀ y a a', g.HasCoverCoords y a → g.HasCoverCoords y a' → g.RelAfterWalls a a'
  surjective : ∀ b, (∀ p ∈ g.tubeStrip .horizontalDeck 1, b = true → ∃ y, g.HasCoverCoords y ((.middle, b), g.normalizedTubeChart .horizontalDeck p)) ∧
    ∀ p ∈ g.tubeStrip .horizontalNeg 1, b = false → ∃ y, g.HasCoverCoords y ((.middle, b), g.normalizedTubeChart .horizontalNeg p)
end GluingData
def CoverCoordsPropertiesHold : Prop := ∀ g : GluingData, g.IsAdmissible → g.CoverCoordsProperties
def CoverCoordsInjectiveModLattice : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ y y' a a', g.HasCoverCoords y a → g.HasCoverCoords y' a' → g.RelAfterSectors a a' →
  y'.1 = y.1 ∧ ∃ j k, y'.2 = y.2 + g.torusLattice j k
def CoverCoordsLocallySmooth : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ y a, g.HasCoverCoords y a →
  ∃ φ : ComplexTwoSpace → ComplexTwoSpace, IsSmoothLocalDiffeomorphAt φ y ∧ φ y = a.2 ∧ ∀ᶠ y' in 𝓝 y, g.HasCoverCoords y' (a.1, φ y')
def LabelSwapIsFold : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ y a, g.HasCoverCoords y a → (∃ z', g.IsReflection y.2 z') ∧
  ∀ z', g.IsReflection y.2 z' → ∃ a', g.HasCoverCoords ((conj y.1)⁻¹, z') a' ∧ g.RelAfterFolds (swapLabel a.1, a.2) a'
def SwapFixedClassesOnFoldLocus : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ a : LabeledPiece × ComplexTwoSpace, a.2 ∈ g.pieceDomain a.1 → g.RelAfterSectors a (swapLabel a.1, a.2) →
  ∃ y a', g.HasCoverCoords y a' ∧ g.RelAfterSectors a a' ∧ ‖y.1‖ = 1 ∧ g.IsReflection y.2 y.2

structure FixedCurveCollar (g : GluingData) where
  collarMap : ℝ × ℝ → ℂ
  heightFunction : ℝ → ℝ
  isLocalDiffeomorphAt : ∀ θ n, |n| < 1 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ collarMap (θ, n)
  map_add_two_pi : ∀ θ n, |n| < 1 → collarMap (θ + 2 * π, n) = collarMap (θ, n) + g.torusLattice (-1) 2
  eq_of_collarMap_eq_add_torusLattice : ∀ θ n θ' n' j k, |n| < 1 → |n'| < 1 → collarMap (θ', n') = collarMap (θ, n) + g.torusLattice j k →
    n' = n ∧ ∃ m : ℤ, θ' = θ + m * (2 * π)
  reflection_map_neg : ∀ θ n, |n| < 1 → g.IsReflection (collarMap (θ, n)) (collarMap (θ, -n))
  map_mem_awayFromCusps : ∀ θ n, |n| < 1 → collarMap (θ, n) ∈ g.cuspComplement
  strictMono_im_map_zero : StrictMono fun θ => (collarMap (θ, 0)).im
  areaTwist_pos_of_pos : ∀ θ n, 0 < n → n < 1 → 0 < 2 * g.areaCoord (collarMap (θ, n)).re + g.twists.angularTwist (collarMap (θ, n)).im
  contDiffOn_height : ContDiffOn ℝ ∞ heightFunction (Ioo (-1) 1)
  deriv_height_pos : ∀ h, |h| < 1 → 0 < deriv heightFunction h
  height_neg : ∀ h, heightFunction (-h) = -heightFunction h
  abs_height_lt_heightUnit : ∀ h, |h| < 1 → |heightFunction h| < g.heightUnit
def FixedCurveCollar.coverCoords {g : GluingData} (C : FixedCurveCollar g) (t₁ : Circle) (θ : ℝ) (z : ℂ) : ComplexTwoSpace :=
  ((Real.exp (C.heightFunction z.im) : ℝ) * (t₁ : ℂ), C.collarMap (θ, z.re))

structure QuotientModel (g : GluingData) (C : FixedCurveCollar g) (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] where
  pieceMap : LabeledPiece → ComplexTwoSpace → X
  tubularInvolution : TubularInvolution X
  isQuotientPresentation : IsQuotientPresentation g.pieceDomain g.RelAfterSectors pieceMap
  isEtaleEquivalence : IsEtaleEquivalence g.pieceDomain g.RelAfterSectors
  involution_pieceMap : ∀ i, ∀ u ∈ g.pieceDomain i, tubularInvolution.involution (pieceMap i u) = pieceMap (swapLabel i) u
  tube_eq_pieceMap : ∀ t₁ θ z a, ‖z‖ < 1 → g.HasCoverCoords (C.coverCoords t₁ θ z) a → tubularInvolution.tube ((t₁, Circle.exp θ), z) = pieceMap a.1 a.2

def ExistsQuotientModel : Prop := ∀ g : GluingData, g.IsAdmissible → ∀ C : FixedCurveCollar g,
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace RealFourSpace X) (_ : ClosedFourManifold X)
    (_ : SecondCountableTopology X), Nonempty (QuotientModel g C X)

def GluingData.ExistsRetractionFamily (g : GluingData) : Prop := ∃ r : ℝ × ComplexTwoSpace → ComplexTwoSpace, ContinuousOn r (Icc 0 1 ×ˢ genericLocus) ∧
  ∀ t ∈ Icc (0 : ℝ) 1, (∀ u ∈ genericLocus, r (t, u) ∈ g.setOfLogRadiusGe t) ∧ ∀ u ∈ g.setOfLogRadiusGe t, r (t, u) = u
def AdmissibleHasRetractionFamily : Prop := ∀ g : GluingData, g.IsAdmissible → g.ExistsRetractionFamily

end MonopoleEquations.BubbleGluing
