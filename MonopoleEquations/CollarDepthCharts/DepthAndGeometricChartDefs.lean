import MonopoleEquations.CollarDepthCharts.CollarEndChart
import MonopoleEquations.NeckMetricEstimates.HolomorphicAdaptedCharts
import MonopoleEquations.NeckMetricEstimates.SincLogProfile
open scoped ContDiff Topology Real ComplexConjugate Manifold
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

structure StepFunctionPair where
  nearIsometricStep : ℝ → ℝ
  symmetricStep : ℝ → ℝ
  contDiff_nearIsometricStep : ContDiff ℝ ∞ nearIsometricStep
  nearIsometricStep_eq_zero_of_nonpos : ∀ t ≤ 0, nearIsometricStep t = 0
  nearIsometricStep_eq_one_of_one_le : ∀ t, 1 ≤ t → nearIsometricStep t = 1
  deriv_nearIsometricStep_bounds : ∀ t, 0 ≤ deriv nearIsometricStep t ∧ deriv nearIsometricStep t ≤ 1 + 1 / 10 ^ 6
  contDiff_symmetricStep : ContDiff ℝ ∞ symmetricStep
  symmetricStep_eq_zero_of_le : ∀ t ≤ 5 / 10 ^ 6, symmetricStep t = 0
  symmetricStep_eq_self_of_mem : ∀ t, 1 / 10 ^ 5 ≤ t → t ≤ 1 - 1 / 10 ^ 5 → symmetricStep t = t
  symmetricStep_add_symmetricStep_one_sub : ∀ t, symmetricStep t + symmetricStep (1 - t) = 1
  deriv_symmetricStep_nonneg : ∀ t, 0 ≤ deriv symmetricStep t
def StepFunctionPairExists : Prop := Nonempty StepFunctionPair

def secondComplexCoordinate (x : RealFourSpace) : ℂ := (realFourSpaceToComplexPair x).2
def lengthScale (c : ConstantChoice) (L : ℝ) : ℝ := 2 * L + 2 * c.lengthOffset
def widthScale (c : ConstantChoice) (L cW y β : ℝ) : ℝ :=
  lengthScale c L * Real.exp (y * smoothStep (Real.log (cW * L / (c.lengthOffset + β)) / (Real.log L / 2)))
def horizontalPosDepth (c : ConstantChoice) (g : GluingData) (w : ℂ) : ℝ := 3 * g.depth + logNorm (cutoffOneSubAtThreePoints w) + rampedDepthCorrection c.initialDepth .horizontalDeck w
def horizontalNegDepth (c : ConstantChoice) (g : GluingData) (z : ℂ) : ℝ := g.depth - logNorm (cutoffOneSubAtThreePoints (g.normalizedBaseCoord z)⁻¹) + rampedDepthCorrection c.initialDepth .horizontalNeg (g.twistedBaseCoord z)
open Classical in
def piecewiseDepth (c : ConstantChoice) (g : GluingData) (z : ℂ) : ℝ :=
  if h : ∃ j : ℤ, z ∈ g.sheetRegion j then horizontalPosDepth c g (Complex.exp (z - h.choose * g.depth))
  else if h : ∃ j : ℤ × ℤ, z ∈ g.latticeDiskRegion j.1 j.2 then horizontalNegDepth c g (z - g.torusLattice h.choose.1 h.choose.2) else 0
def logConformalFactor (c : ConstantChoice) (g : GluingData) (x : RealFourSpace) : ℝ := piecewiseDepth c g (secondComplexCoordinate x) - x 0

section
variable (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) (S : StepFunctionPair) (cW : ℝ)
def heightExcess (z : ℂ) : ℝ := piecewiseDepth c g z + be z / 2 - g.depth
def cappedShiftedDepth (x : RealFourSpace) : ℝ :=
  let p := c.lengthOffset + logConformalFactor c g x + be (secondComplexCoordinate x) / 2
  p - heightExcess c g be (secondComplexCoordinate x) * S.nearIsometricStep ((p - g.depth / 10 ^ 6) / ((1 + 1 / 10 ^ 6) * (heightExcess c g be (secondComplexCoordinate x) + g.depth / 10 ^ 6)))
def geometricDepth (y : ℝ) (x : RealFourSpace) : ℝ := cappedShiftedDepth c g be S x +
  (widthScale c g.depth cW y (be (secondComplexCoordinate x)) - lengthScale c g.depth) * S.symmetricStep (cappedShiftedDepth c g be S x / lengthScale c g.depth) - c.lengthOffset - be (secondComplexCoordinate x) / 2
def geometricChart (y : ℝ) (x : RealFourSpace) : RealFourSpace := WithLp.toLp 2 ![-(c.lengthOffset + geometricDepth c g be S cW y x), x 1, x 2, x 3]
def chartCuspComplement (g : GluingData) : Set RealFourSpace := {x | secondComplexCoordinate x ∈ g.cuspComplement}
end
def collarHeight (c : ConstantChoice) (L h : ℝ) : ℝ := lengthScale c L / π * TubeModelGeometry.arctanSinh h

section
variable (c : ConstantChoice) {g : GluingData} (X : ExtendedCollar g)
def domainWithoutTube (c : ConstantChoice) (g : GluingData) : Set RealFourSpace :=
  {x | secondComplexCoordinate x ∈ g.cuspComplement ∧ -collarHeight c g.depth (TubeModelGeometry.invTubeRadius / 2) < x 0 ∧ sixteenthRoot g.depth < logConformalFactor c g x}
def domainAwayFromTube : Set RealFourSpace := {x ∈ domainWithoutTube c g | ∀ y ∈ prongChartDomain, IsDeckOrFoldRelated g (X.collarChart y) x → 3 < evenCoordsNorm y}
def innerRegion : Set RealFourSpace := {x | secondComplexCoordinate x ∈ g.cuspComplementBoundedLog ∧ 0 ≤ x 0 ∧ 7 / 5 * sixteenthRoot g.depth ≤ logConformalFactor c g x ∧
  ∀ y ∈ prongChartDomain, IsDeckOrFoldRelated g (X.collarChart y) x → 5 ≤ evenCoordsNorm y}
end

structure IsAdmissibleBaseDepth (c : ConstantChoice) (g : GluingData) (be : ℂ → ℝ) : Prop where
  isOpen_cuspComplement : IsOpen g.cuspComplement
  mem_sheetRegion_or_mem_latticeDiskRegion : ∀ z ∈ g.cuspComplement, (∃ j, z ∈ g.sheetRegion j) ∨ ∃ j k, z ∈ g.latticeDiskRegion j k
  contDiffOn : ContDiffOn ℝ ∞ be g.cuspComplement
  add_torusLattice : ∀ j k, ∀ z ∈ g.cuspComplement, z + g.torusLattice j k ∈ g.cuspComplement ∧ be (z + g.torusLattice j k) = be z
  eq_zero_of_mem_sheetRegion : ∀ j, ∀ z ∈ g.sheetRegion j, z ∈ g.cuspComplement ∧ be z = 0
  eq_of_mem_latticeDiskRegion : ∀ j k, ∀ z ∈ g.latticeDiskRegion j k, be z = c.triangularEndDepthSum .horizontalNeg (g.twistedBaseCoord (z - g.torusLattice j k))
  reflection_invariant : ∀ z ∈ g.cuspComplement, ∀ z', g.IsReflection z z' → z' ∈ g.cuspComplement ∧ be z' = be z

def EventuallyForAllGluings (P : ConstantChoice → ℝ → (g : GluingData) → (ℂ → ℝ) → Prop) : Prop := ∀ᶠ c in constantChoiceFilter, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L in atTop,
  ∀ g : GluingData, g.params = c.parameters → g.depth = L → ∀ be, IsAdmissibleBaseDepth c g be → P c C g be

def BaseHeightSpec : Prop := EventuallyForAllGluings fun c C g be =>
  (∀ j, ∀ z ∈ g.sheetRegion j, piecewiseDepth c g z = horizontalPosDepth c g (Complex.exp (z - j * g.depth))) ∧
  (∀ j k, ∀ z ∈ g.latticeDiskRegion j k, piecewiseDepth c g z = horizontalNegDepth c g (z - g.torusLattice j k)) ∧ ContDiffOn ℝ ∞ (piecewiseDepth c g) g.cuspComplement ∧
  ∀ z ∈ g.cuspComplement, (∀ j k, piecewiseDepth c g (z + g.torusLattice j k) = piecewiseDepth c g z) ∧ 0 ≤ be z ∧ be z ≤ g.depth / 2 ∧
    -C ≤ heightExcess c g be z ∧ heightExcess c g be z ≤ 2 * g.depth + C ∧ (C ≤ be z → heightExcess c g be z = 0)

def DepthCompatibilitySpec : Prop := EventuallyForAllGluings fun c _ g be => IsOpen (domainWithoutTube c g) ∧
  (∀ x : RealFourSpace, secondComplexCoordinate x ∈ g.cuspComplement → -1 < g.scaledLogNorm (expChart x).1 → sixteenthRoot g.depth / 2 < logConformalFactor c g x → expChart x ∈ g.extendedCoverDomain) ∧
  ∀ x a, g.HasExtendedCoverCoords (expChart x) a → (sixteenthRoot g.depth / 2 < logConformalFactor c g x ∨ sixteenthRoot g.depth / 2 < c.depth .horizontalNeg a.2 + c.depth .horizontalDeck a.2) →
    (secondComplexCoordinate x ∈ g.cuspComplement → c.depth .horizontalNeg a.2 + c.depth .horizontalDeck a.2 = logConformalFactor c g x ∧
      (a.1.2 = false → c.depth .verticalDeck a.2 + c.depth .verticalInvDeck a.2 = be (secondComplexCoordinate x) ∧ c.depth .horizontalDeck a.2 = 0) ∧
      (a.1.2 = true → be (secondComplexCoordinate x) = 0 ∧ c.depth .horizontalNeg a.2 = 0) ∧
      ∃ p ∈ c.deepLocus (if a.1.2 then .horizontalDeck else .horizontalNeg), tubeChart c.parameters (if a.1.2 then .horizontalDeck else .horizontalNeg) p = a.2 ∧
        tubeLogWeight c.initialDepth (if a.1.2 then .horizontalDeck else .horizontalNeg) p = logConformalFactor c g x)

def GeometricChartSpec : Prop := EventuallyForAllGluings fun c _ g be => ∀ (S : StepFunctionPair) (cW : ℝ), 1 ≤ cW * √g.depth → cW ≤ 1 / 10 ^ 6 →
  IsOpen (chartCuspComplement g) ∧ ContDiffOn ℝ ∞ (fun p : ℝ × RealFourSpace => geometricChart c g be S cW p.1 p.2) (univ ×ˢ chartCuspComplement g) ∧
  ∀ y, 0 ≤ y → (∃ Ti : RealFourSpace → RealFourSpace, ContDiffOn ℝ ∞ Ti (chartCuspComplement g) ∧ ∀ x ∈ chartCuspComplement g, Ti (geometricChart c g be S cW y x) = x ∧
      geometricChart c g be S cW y (Ti x) = x ∧ secondComplexCoordinate (Ti x) = secondComplexCoordinate x ∧ Ti x 1 = x 1) ∧
    ∀ x ∈ chartCuspComplement g, secondComplexCoordinate (geometricChart c g be S cW y x) = secondComplexCoordinate x ∧ (fderiv ℝ (geometricChart c g be S cW y) x).IsInvertible ∧
      0 < (fderiv ℝ (geometricChart c g be S cW y) x).det ∧
      (∀ x', secondComplexCoordinate x' = secondComplexCoordinate x → (x 0 < x' 0 ↔ geometricChart c g be S cW y x 0 < geometricChart c g be S cW y x' 0)) ∧
      (∀ x', IsDeckRelated g x x' → geometricChart c g be S cW y x' = geometricChart c g be S cW y x + (x' - x)) ∧
      lengthScale c g.depth ≤ widthScale c g.depth cW y (be (secondComplexCoordinate x)) ∧
      (logConformalFactor c g x ≤ g.depth / 10 ^ 7 ∨ cW * g.depth ≤ c.lengthOffset + be (secondComplexCoordinate x) → geometricDepth c g be S cW y x = logConformalFactor c g x) ∧
      (|x 0 / lengthScale c g.depth| ≤ 1 / 2 - 1 / 10 ^ 5 → c.lengthOffset + geometricDepth c g be S cW y x + be (secondComplexCoordinate x) / 2 =
        widthScale c g.depth cW y (be (secondComplexCoordinate x)) * (1 / 2 - x 0 / lengthScale c g.depth))

def CollarHeightSpec : Prop := ∀ c : ConstantChoice, ∀ L : ℝ, 1 ≤ c.lengthOffset → 1000 * c.lengthOffset ≤ L → ContDiff ℝ ∞ (collarHeight c L) ∧
  (∀ h, 0 < deriv (collarHeight c L) h ∧ collarHeight c L (-h) = -collarHeight c L h ∧ (|h| < 1 → |collarHeight c L (TubeModelGeometry.invTubeRadius * h)| < L / 1000) ∧
    (|h| ≤ 11 → |collarHeight c L h / lengthScale c L| ≤ 1 / 2 - 1 / 10 ^ 5) ∧ (h < 11 → L / 10 ^ 5 ≤ c.lengthOffset + L - collarHeight c L h)) ∧
  StrictMono (collarHeight c L)

def IsAdaptedExtendedCollar (c : ConstantChoice) {g : GluingData} (X : ExtendedCollar g) (be : ℂ → ℝ) : Prop :=
  X.heightFunction = collarHeight c g.depth ∧ ∀ θ n, |n| < 11 → X.collarMap (θ, n) ∈ g.cuspComplementBoundedLog ∧ be (X.collarMap (θ, n)) = 0

def DeckFoldRelationSpec : Prop := EventuallyForAllGluings fun c _ g be => (∀ x, IsDeckOrFoldRelated g x x) ∧
  (∀ x ∈ chartCuspComplement g, ∀ x', IsDeckOrFoldRelated g x x' → x' ∈ chartCuspComplement g ∧ IsDeckOrFoldRelated g x' x ∧ |x' 0| = |x 0| ∧ be (secondComplexCoordinate x') = be (secondComplexCoordinate x) ∧
    (secondComplexCoordinate x ∈ g.cuspComplementBoundedLog → secondComplexCoordinate x' ∈ g.cuspComplementBoundedLog) ∧ ∀ x'', IsDeckOrFoldRelated g x' x'' → IsDeckOrFoldRelated g x x'') ∧
  ∀ X : ExtendedCollar g, IsAdaptedExtendedCollar c X be → (∀ y ∈ truncatedSlab 11, X.collarChart y ∈ chartCuspComplement g ∧ IsSmoothNear X.collarChart y ∧ (fderiv ℝ X.collarChart y).IsInvertible ∧
      (∀ a b : ℤ, IsDeckRelated g (X.collarChart y) (X.collarChart (TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) y))) ∧
      IsFoldRelated g (X.collarChart y) (X.collarChart (TubeModelGeometry.negPlaneInvolution y))) ∧
    (∀ y ∈ truncatedSlab 11, ∀ y' ∈ truncatedSlab 11, IsDeckOrFoldRelated g (X.collarChart y) (X.collarChart y') → ∃ a b : ℤ,
      y' = TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) y ∨ y' = TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) (TubeModelGeometry.negPlaneInvolution y)) ∧
    ∀ ρ ≤ 9, ∀ x ∈ chartCuspComplement g, -collarHeight c g.depth (TubeModelGeometry.invTubeRadius / 2) < x 0 → (∀ y ∈ prongChartDomain, IsDeckOrFoldRelated g (X.collarChart y) x → ρ < evenCoordsNorm y) →
      ∀ᶠ x' in 𝓝 x, ∀ y ∈ prongChartDomain, IsDeckOrFoldRelated g (X.collarChart y) x' → ρ < evenCoordsNorm y

def CollarDomainSpec : Prop := EventuallyForAllGluings fun c _ g be => ∀ X : ExtendedCollar g, IsAdaptedExtendedCollar c X be →
  IsOpen (domainAwayFromTube c X) ∧ innerRegion c X ⊆ domainAwayFromTube c X ∧
  (∀ x ∈ domainAwayFromTube c X, ∃ a, g.HasExtendedCoverCoords (expChart x) a ∧ sixteenthRoot g.depth < c.depth .horizontalNeg a.2 + c.depth .horizontalDeck a.2) ∧
  (∀ x ∈ prongChartDomain, ∃ a, g.HasExtendedCoverCoords (expChart (X.collarChart x)) a ∧ a.2 ∉ modelFrameRegion c g 2 (2 / 5)) ∧
  (∀ y ∈ prongChartDomain, 3 < evenCoordsNorm y → X.collarChart y ∈ domainAwayFromTube c X) ∧
  (∀ x ∈ domainAwayFromTube c X, ∀ a, g.HasExtendedCoverCoords (expChart x) a → a.2 ∈ modelFrameRegion c g 2 (2 / 5) →
    logConformalFactor c g x < 2 * sixteenthRoot g.depth ∨ 2 / 5 * g.depth < be (secondComplexCoordinate x)) ∧
  ∀ u ∈ g.middlePieceAwayFromCorners, u ∈ modelFrameRegion c g (3 / 2) (9 / 20) ∨ ∃ b a, g.RelAfterWalls a ((.middle, b), u) ∧
    ((∃ x ∈ innerRegion c X, g.HasExtendedCoverCoords (expChart x) a) ∨ ∃ y ∈ prongChartDomain, 0 ≤ y 2 ∧ evenCoordsNorm y ≤ 6 ∧ g.HasExtendedCoverCoords (expChart (X.collarChart y)) a)

end MonopoleEquations.BubbleGluing
