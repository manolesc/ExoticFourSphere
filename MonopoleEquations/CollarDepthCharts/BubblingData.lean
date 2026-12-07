import MonopoleEquations.CollarDepthCharts.DepthAndGeometricChartDefs
import MonopoleEquations.NeckMetricEstimates.BubblingData
open scoped ContDiff Topology Real ComplexConjugate Manifold ENNReal
open Set Metric Filter FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations.BubbleGluing

def PiecewiseDepthProperties : ConstantChoice → ℝ → (g : GluingData) → (ℂ → ℝ) → Prop := fun c C g be =>
  (∀ j, ∀ z ∈ g.sheetRegion j, piecewiseDepth c g z = horizontalPosDepth c g (Complex.exp (z - j * g.depth))) ∧
  (∀ j k, ∀ z ∈ g.latticeDiskRegion j k, piecewiseDepth c g z = horizontalNegDepth c g (z - g.torusLattice j k)) ∧ ContDiffOn ℝ ∞ (piecewiseDepth c g) g.cuspComplement ∧
  ∀ z ∈ g.cuspComplement, (∀ j k, piecewiseDepth c g (z + g.torusLattice j k) = piecewiseDepth c g z) ∧ 0 ≤ be z ∧ be z ≤ g.depth / 2 ∧
    -C ≤ heightExcess c g be z ∧ heightExcess c g be z ≤ 2 * g.depth + C ∧ (C ≤ be z → heightExcess c g be z = 0)
theorem baseHeightSpec_eq : BaseHeightSpec = EventuallyForAllGluings PiecewiseDepthProperties := rfl

def CoverDepthCompatible : ConstantChoice → ℝ → (g : GluingData) → (ℂ → ℝ) → Prop := fun c _ g be => IsOpen (domainWithoutTube c g) ∧
  (∀ x : RealFourSpace, secondComplexCoordinate x ∈ g.cuspComplement → -1 < g.scaledLogNorm (expChart x).1 → sixteenthRoot g.depth / 2 < logConformalFactor c g x → expChart x ∈ g.extendedCoverDomain) ∧
  ∀ x a, g.HasExtendedCoverCoords (expChart x) a → (sixteenthRoot g.depth / 2 < logConformalFactor c g x ∨ sixteenthRoot g.depth / 2 < c.depth .horizontalNeg a.2 + c.depth .horizontalDeck a.2) →
    (secondComplexCoordinate x ∈ g.cuspComplement → c.depth .horizontalNeg a.2 + c.depth .horizontalDeck a.2 = logConformalFactor c g x ∧
      (a.1.2 = false → c.depth .verticalDeck a.2 + c.depth .verticalInvDeck a.2 = be (secondComplexCoordinate x) ∧ c.depth .horizontalDeck a.2 = 0) ∧
      (a.1.2 = true → be (secondComplexCoordinate x) = 0 ∧ c.depth .horizontalNeg a.2 = 0) ∧
      ∃ p ∈ c.deepLocus (if a.1.2 then .horizontalDeck else .horizontalNeg), tubeChart c.parameters (if a.1.2 then .horizontalDeck else .horizontalNeg) p = a.2 ∧
        tubeLogWeight c.initialDepth (if a.1.2 then .horizontalDeck else .horizontalNeg) p = logConformalFactor c g x)
theorem depthCompatibilitySpec_eq : DepthCompatibilitySpec = EventuallyForAllGluings CoverDepthCompatible := rfl

def DepthTransformProperties : ConstantChoice → ℝ → (g : GluingData) → (ℂ → ℝ) → Prop := fun c _ g be => ∀ (S : StepFunctionPair) (cW : ℝ), 1 ≤ cW * √g.depth → cW ≤ 1 / 10 ^ 6 →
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
theorem geometricChartSpec_eq : GeometricChartSpec = EventuallyForAllGluings DepthTransformProperties := rfl

def ChartRelationProperties : ConstantChoice → ℝ → (g : GluingData) → (ℂ → ℝ) → Prop := fun c _ g be => (∀ x, IsDeckOrFoldRelated g x x) ∧
  (∀ x ∈ chartCuspComplement g, ∀ x', IsDeckOrFoldRelated g x x' → x' ∈ chartCuspComplement g ∧ IsDeckOrFoldRelated g x' x ∧ |x' 0| = |x 0| ∧ be (secondComplexCoordinate x') = be (secondComplexCoordinate x) ∧
    (secondComplexCoordinate x ∈ g.cuspComplementBoundedLog → secondComplexCoordinate x' ∈ g.cuspComplementBoundedLog) ∧ ∀ x'', IsDeckOrFoldRelated g x' x'' → IsDeckOrFoldRelated g x x'') ∧
  ∀ X : ExtendedCollar g, IsAdaptedExtendedCollar c X be → (∀ y ∈ truncatedSlab 11, X.collarChart y ∈ chartCuspComplement g ∧ IsSmoothNear X.collarChart y ∧ (fderiv ℝ X.collarChart y).IsInvertible ∧
      (∀ a b : ℤ, IsDeckRelated g (X.collarChart y) (X.collarChart (TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) y))) ∧
      IsFoldRelated g (X.collarChart y) (X.collarChart (TubeModelGeometry.negPlaneInvolution y))) ∧
    (∀ y ∈ truncatedSlab 11, ∀ y' ∈ truncatedSlab 11, IsDeckOrFoldRelated g (X.collarChart y) (X.collarChart y') → ∃ a b : ℤ,
      y' = TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) y ∨ y' = TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) (TubeModelGeometry.negPlaneInvolution y)) ∧
    ∀ ρ ≤ 9, ∀ x ∈ chartCuspComplement g, -collarHeight c g.depth (TubeModelGeometry.invTubeRadius / 2) < x 0 → (∀ y ∈ prongChartDomain, IsDeckOrFoldRelated g (X.collarChart y) x → ρ < evenCoordsNorm y) →
      ∀ᶠ x' in 𝓝 x, ∀ y ∈ prongChartDomain, IsDeckOrFoldRelated g (X.collarChart y) x' → ρ < evenCoordsNorm y
theorem deckFoldRelationSpec_eq : DeckFoldRelationSpec = EventuallyForAllGluings ChartRelationProperties := rfl

def DomainProperties : ConstantChoice → ℝ → (g : GluingData) → (ℂ → ℝ) → Prop := fun c _ g be => ∀ X : ExtendedCollar g, IsAdaptedExtendedCollar c X be →
  IsOpen (domainAwayFromTube c X) ∧ innerRegion c X ⊆ domainAwayFromTube c X ∧
  (∀ x ∈ domainAwayFromTube c X, ∃ a, g.HasExtendedCoverCoords (expChart x) a ∧ sixteenthRoot g.depth < c.depth .horizontalNeg a.2 + c.depth .horizontalDeck a.2) ∧
  (∀ x ∈ prongChartDomain, ∃ a, g.HasExtendedCoverCoords (expChart (X.collarChart x)) a ∧ a.2 ∉ modelFrameRegion c g 2 (2 / 5)) ∧
  (∀ y ∈ prongChartDomain, 3 < evenCoordsNorm y → X.collarChart y ∈ domainAwayFromTube c X) ∧
  (∀ x ∈ domainAwayFromTube c X, ∀ a, g.HasExtendedCoverCoords (expChart x) a → a.2 ∈ modelFrameRegion c g 2 (2 / 5) →
    logConformalFactor c g x < 2 * sixteenthRoot g.depth ∨ 2 / 5 * g.depth < be (secondComplexCoordinate x)) ∧
  ∀ u ∈ g.middlePieceAwayFromCorners, u ∈ modelFrameRegion c g (3 / 2) (9 / 20) ∨ ∃ b a, g.RelAfterWalls a ((.middle, b), u) ∧
    ((∃ x ∈ innerRegion c X, g.HasExtendedCoverCoords (expChart x) a) ∨ ∃ y ∈ prongChartDomain, 0 ≤ y 2 ∧ evenCoordsNorm y ≤ 6 ∧ g.HasExtendedCoverCoords (expChart (X.collarChart y)) a)
theorem collarDomainSpec_eq : CollarDomainSpec = EventuallyForAllGluings DomainProperties := rfl

def ramp (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, smoothStep u
def softCap (R q : ℝ) : ℝ := q - ramp (q - (R + 6))
def staggeredStep (i s : ℝ) : ℝ := smoothStep (6 * s - i + 1)

structure DeformationData where
  constantData : BubblingData
  stepFunctions : StepFunctionPair
  collar : ExtendedCollar constantData.gluing
  boundConstant : ℝ
  scaleConstant : ℝ
  constant : ℝ
  capRadius : ℝ
  radiusOffset : ℝ
  baseConstant : ℝ
  eta : ℝ
  theta : ℝ
  intermediateDeformationTime : ℝ

namespace DeformationData
variable (a : DeformationData)
def depth : ℝ := a.constantData.gluing.depth
def lengthOffset : ℝ := a.constantData.constants.lengthOffset
def deformationTime : ℝ := a.constantData.baseData.deformationTime
def deformationSchedule (s : ℝ) : ℝ := a.deformationTime * staggeredStep 1 s + (a.intermediateDeformationTime - a.deformationTime) * staggeredStep 2 s + (a.deformationTime + 1 - a.intermediateDeformationTime) * staggeredStep 5 s
def widthParameter (s : ℝ) : ℝ := 1 - staggeredStep 3 s - staggeredStep 4 s
def lowerScaleCutoff (t : ℝ) : ℝ := smoothStep (t / a.depth ^ (1 / 5 : ℝ) - 1)
def upperScaleCutoff (t : ℝ) : ℝ := smoothStep (2 * Real.log (t / a.depth ^ 3) / Real.log a.depth)
def schedule (s t : ℝ) : ℝ := a.deformationSchedule s * a.lowerScaleCutoff t + a.deformationTime * (1 - staggeredStep 1 s) * a.upperScaleCutoff t
def foldValue (s : ℝ) : ℝ := a.deformationSchedule s + a.deformationTime * (1 - staggeredStep 1 s)
def periodScale (s : ℝ) : ℝ := a.constantData.baseData.periodScale (a.foldValue s)
def angularPeriod (s : ℝ) : ℝ := π / a.constantData.widthOfDepth (widthParameter s) 0
def productOffsetAlongPath (s : ℝ) : ℝ := a.constantData.productOffset (widthParameter s) (a.foldValue s)
def pathGeometricChart (s : ℝ) : RealFourSpace → RealFourSpace := geometricChart a.constantData.constants a.constantData.gluing a.constantData.baseData.depth a.stepFunctions a.constantData.kappa (a.constantData.widthExponent (widthParameter s))
def pulledBackFrame (s : ℝ) : Frame := pullbackFrame (a.constantData.frameOfSchedule (widthParameter s) (a.schedule s)) (a.pathGeometricChart s)
def pulledBackLogVolumeRatio (s : ℝ) : RealFourSpace → ℝ := a.constantData.logVolumeRatioOfSchedule (widthParameter s) (a.schedule s) ∘ a.pathGeometricChart s
def domainAwayFromTube : Set RealFourSpace := BubbleGluing.domainAwayFromTube a.constantData.constants a.collar
def innerRegion : Set RealFourSpace := BubbleGluing.innerRegion a.constantData.constants a.collar
def depthThreshold : ℝ := 2 * (a.lengthOffset + a.boundConstant)
def rampedLogDistance (x : RealFourSpace) : ℝ := (ramp (Real.log ((a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) / a.depth ^ (1 / 4 : ℝ))) +
  ramp (Real.log (a.depth ^ (1 / 10 : ℝ) / (a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x))) +
  ramp (Real.log ((a.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate x)) / a.depthThreshold))) / a.constant
def initialTimeFunction (x : RealFourSpace) : ℝ := a.capRadius + 2 - softCap a.capRadius (a.rampedLogDistance x)
def timeOfRadius (r : ℝ) : ℝ := a.capRadius + 2 - softCap a.capRadius (ramp (a.capRadius + 5 / 2 - (r - a.radiusOffset) / a.constant))
def defaultRadius : ℝ := a.radiusOffset + a.constant * (a.capRadius + 3) + 10
def geometricHeight (p : ℝ) (x : RealFourSpace) : ℝ := -Real.log (Real.tan (π * BubblingData.height x / (2 * a.constantData.widthAt p x)))
def InStrip (σ : ℝ) (j k : ℤ) (z : ℂ) : Prop :=
  |((a.constantData.baseData.baseData σ).coord (z + a.constantData.gluing.torusLattice j k)).re| < π / a.constantData.baseData.periodScale σ - a.constantData.baseData.stripMargin
open Classical in
def radius (x : RealFourSpace) : ℝ := if h : ∃ j : ℤ × ℤ, a.InStrip (a.deformationTime + 1) j.1 j.2 (secondComplexCoordinate x) then
  ‖(⟨a.constantData.stripCoord (a.deformationTime + 1) h.choose.1 h.choose.2 x, a.geometricHeight (-1) (a.pathGeometricChart 1 x)⟩ : ℂ)‖ else a.defaultRadius
def terminalTimeFunction (x : RealFourSpace) : ℝ := a.timeOfRadius (a.radius x)
def timeFunction (s : ℝ) (x : RealFourSpace) : ℝ := (1 - staggeredStep 6 s) * a.initialTimeFunction x + staggeredStep 6 s * a.terminalTimeFunction x
def baseTime (s : ℝ) : ℝ := (1 - staggeredStep 6 s) * (-9 / 2) + staggeredStep 6 s * (a.capRadius + 2)
open Classical in
def prongCutoff (x : RealFourSpace) : ℝ :=
  if h : ∃ y ∈ prongChartDomain, IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart y) x then TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex h.choose) else 1
def seamCutoff (x : RealFourSpace) : ℝ := smoothStep (Real.log (BubblingData.height x) - 3 * Real.log a.depth + 2) *
  smoothStep (7 / 2 * Real.log a.depth + 2 - Real.log (BubblingData.height x)) * smoothStep (Real.log a.depthThreshold + 2 - Real.log (a.lengthOffset + a.constantData.baseDepth x))
def dislocationCutoff (p : ℝ) (x : RealFourSpace) : ℝ := smoothStep (Real.log ((a.lengthOffset + a.constantData.baseDepth x) / (a.constantData.kappa * √a.depth)) + 3) *
  smoothStep (Real.log (a.constantData.kappa * a.depth / (a.lengthOffset + a.constantData.baseDepth x)) + 3) * smoothStep (4 * (BubblingData.height x / a.constantData.widthAt p x) / a.constantData.kappa - 2) *
  smoothStep (4 * (a.constantData.oppositeHeight p x / a.constantData.widthAt p x) / a.constantData.kappa - 2)
def geometricCutoff (s : ℝ) (x : RealFourSpace) : ℝ :=
  (if s ≤ 1 / 6 then 1 - a.seamCutoff x else 1) * (if s ≤ 4 / 6 then 1 - a.dislocationCutoff (widthParameter s) x else 1)
def cutoff (s : ℝ) (x : RealFourSpace) : ℝ := a.prongCutoff x * a.geometricCutoff s (a.pathGeometricChart s x)
def weight (s : ℝ) : ℝ :=
  if s ≤ 5 / 6 then min a.depth⁻¹ (a.periodScale s) * a.depth ^ (-1 / 3 : ℝ) else Real.exp (a.radiusOffset / 2) / a.depth ^ 4
def cutoffWeight (s : ℝ) : ℝ := if s ≤ 4 / 6 then a.depth ^ (-7 / 5 : ℝ) else 0

structure IsAdmissible (C₁ : ℝ) : Prop where
  gluing_isAdmissible : a.constantData.gluing.IsAdmissible
  gluing_params_eq_parameters : a.constantData.gluing.params = a.constantData.constants.parameters
  constant_bounds : 1 ≤ a.boundConstant ∧ 1 ≤ a.scaleConstant ∧ 1 ≤ a.constant ∧ 1 ≤ C₁ ∧ 0 ≤ a.capRadius ∧ 0 < a.eta ∧ 0 < a.theta ∧ 1 ≤ a.lengthOffset ∧ 0 < a.constantData.kappa ∧
    a.constantData.kappa ≤ 1 / 10 ^ 8
  baseGeometry : BaseGeometry a.constantData.constants a.constantData.gluing a.collar.collarMap a.constantData.baseData a.boundConstant
  geometricChartProperties : GeometricChartProperties a.constantData a.collar.collarMap a.boundConstant a.scaleConstant a.constant
  isAdaptedExtendedCollar : IsAdaptedExtendedCollar a.constantData.constants a.collar a.constantData.baseData.depth
  mem_Icc_and_periodScale_eq_inv : a.intermediateDeformationTime ∈ Icc a.deformationTime (a.deformationTime + 1) ∧ a.constantData.baseData.periodScale a.intermediateDeformationTime = a.depth⁻¹
  abs_iteratedDeriv_le : ∀ s t₀, 0 < t₀ → ∀ t ∈ Icc (1 / 2 : ℝ) 2, ∀ j, 1 ≤ j → j ≤ 15 →
    |iteratedDeriv j (fun t => a.deformationTime * (1 - staggeredStep 1 s) * a.upperScaleCutoff (t₀ * t)) t| ≤ a.scaleConstant
  lowest_order_estimate : PiecewiseDepthProperties a.constantData.constants C₁ a.constantData.gluing a.constantData.baseData.depth
  zero_depth_estimate : CoverDepthCompatible a.constantData.constants C₁ a.constantData.gluing a.constantData.baseData.depth
  depth_estimate : DepthTransformProperties a.constantData.constants C₁ a.constantData.gluing a.constantData.baseData.depth
  relative_estimate : ChartRelationProperties a.constantData.constants C₁ a.constantData.gluing a.constantData.baseData.depth
  domain_estimate : DomainProperties a.constantData.constants C₁ a.constantData.gluing a.constantData.baseData.depth
end DeformationData

def HoldsForAdmissibleData (P : DeformationData → ℝ → Prop) : Prop := ∀ (c : ConstantChoice) (κ CB Ks C C₁ : ℝ), ∃ C' : ℝ, 1 ≤ C' ∧
  ∀ R C₀ η θ : ℝ, ∀ᶠ R₁ in atTop, ∀ᶠ L in atTop, ∀ a : DeformationData, a.constantData.constants = c → a.constantData.kappa = κ → a.boundConstant = CB → a.scaleConstant = Ks →
    a.constant = C → a.capRadius = R → a.baseConstant = C₀ → a.eta = η → a.theta = θ → a.radiusOffset = R₁ → a.depth = L → a.IsAdmissible C₁ → P a C'

end MonopoleEquations.BubbleGluing
