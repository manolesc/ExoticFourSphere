import MonopoleEquations.CollarDepthCharts.HoldsForAdmissibleData
import MonopoleEquations.ControlledCharts.TubeAndCornerChartProperties
open scoped ContDiff Topology Real ComplexConjugate Manifold ENNReal
open Set Metric Filter FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations.BubbleGluing

def ArctanSinhProperties : Prop := ContDiff ℝ ∞ TubeModelGeometry.arctanSinh ∧ StrictMono TubeModelGeometry.arctanSinh ∧
  (∀ h, TubeModelGeometry.arctanSinh (-h) = -TubeModelGeometry.arctanSinh h ∧ |TubeModelGeometry.arctanSinh h| < π / 2 ∧ Real.arsinh (Real.tan (TubeModelGeometry.arctanSinh h)) = h ∧
    -Real.log (Real.tan (π * (1 / 2 - TubeModelGeometry.arctanSinh h / π) / 2)) = h ∧
    (0 ≤ h → Real.exp (-h) ≤ π / 2 - TubeModelGeometry.arctanSinh h ∧ π / 2 - TubeModelGeometry.arctanSinh h ≤ 2 * Real.exp (-h))) ∧
  (∀ u, |u| < π / 2 → TubeModelGeometry.arctanSinh (Real.arsinh (Real.tan u)) = u ∧ IsSmoothNear (fun t => Real.arsinh (Real.tan t)) u) ∧
  (∀ u, 0 < u → u < 1 → 1 / 2 - TubeModelGeometry.arctanSinh (-Real.log (Real.tan (π * u / 2))) / π = u ∧
    IsSmoothNear (fun t => -Real.log (Real.tan (π * t / 2))) u ∧
    -Real.log (Real.tan (π * (1 - u) / 2)) = Real.log (Real.tan (π * u / 2))) ∧
  ∀ l t, BubblingData.arsinhTanHalf l (-t) = -BubblingData.arsinhTanHalf l t

def CarriesFrameFunctionCancelRight : Prop := ∀ {e e' e'' : Frame} {f f' f'' : RealFourSpace → ℝ} {φ ψ : RealFourSpace → RealFourSpace} {x : RealFourSpace},
  CarriesFrameFunctionAt e e'' f f'' (ψ ∘ φ) 1 x → CarriesFrameFunctionAt e' e'' f' f'' ψ 1 (φ x) → IsSmoothNear φ x →
  (∀ᶠ y in 𝓝 (φ x), (e' y).IsInvertible) → CarriesFrameFunctionAt e e' f f' φ 1 x

def DeformationData.dominatingConstant (a : DeformationData) (C₁ : ℝ) : ℝ :=
  (a.lengthOffset + a.boundConstant + C₁ + 1) * Real.exp (a.constant * (a.capRadius + 8) + a.defaultRadius + 30)
def LargeParameters (a : DeformationData) (C₁ : ℝ) : Prop := a.IsAdmissible C₁ ∧ 5 * a.constant + 20 ≤ a.radiusOffset ∧ 12 ≤ a.defaultRadius ∧ 1 ≤ a.depth ∧
  1000 * a.lengthOffset ≤ a.depth ∧ 1 ≤ a.constantData.kappa * √a.depth ∧
  ∀ p q : ℝ, p + 1 / 100 ≤ q → a.dominatingConstant C₁ * a.depth ^ p ≤ a.constantData.kappa * a.depth ^ q
def LargeParametersForAdmissible : Prop := HoldsForAdmissibleData fun a _ => ∃ C₁, LargeParameters a C₁

def GeometricProperties (a : DeformationData) : Prop :=
  (∀ σ, a.deformationTime ≤ σ → ∀ m : ℤ, a.constantData.baseData.periods σ (-m) (2 * m) = m * (4 * π * Complex.I)) ∧
  (∀ z, ∃! z', a.constantData.gluing.IsReflection z z') ∧ (∀ z z', a.constantData.gluing.IsReflection z z' → a.constantData.gluing.IsReflection z' z) ∧
  (∀ x x' x'', IsFoldRelated a.constantData.gluing x x' → IsFoldRelated a.constantData.gluing x' x ∧ (IsFoldRelated a.constantData.gluing x x'' → x'' = x')) ∧
  (∀ x x', IsDeckRelated a.constantData.gluing x x' → IsDeckRelated a.constantData.gluing x' x ∧ ∀ x'', IsDeckRelated a.constantData.gluing x' x'' → IsDeckRelated a.constantData.gluing x x'') ∧
  (∀ x ∈ chartCuspComplement a.constantData.gluing, ∀ x', IsDeckRelated a.constantData.gluing x x' → x' 0 = x 0 ∧ logConformalFactor a.constantData.constants a.constantData.gluing x' = logConformalFactor a.constantData.constants a.constantData.gluing x ∧
    (∀ s, BubblingData.height (a.pathGeometricChart s x') = BubblingData.height (a.pathGeometricChart s x)) ∧ (x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing → x' ∈ domainWithoutTube a.constantData.constants a.constantData.gluing) ∧
    (x ∈ a.domainAwayFromTube → x' ∈ a.domainAwayFromTube)) ∧
  (∀ s, ∀ x ∈ chartCuspComplement a.constantData.gluing, secondComplexCoordinate (a.pathGeometricChart s x) = secondComplexCoordinate x ∧ a.pathGeometricChart s x 1 = x 1 ∧ a.constantData.baseDepth (a.pathGeometricChart s x) = a.constantData.baseData.depth (secondComplexCoordinate x) ∧
    IsSmoothNear (a.pathGeometricChart s) x ∧ 2 * a.depth ≤ a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x) ∧
    (∀ h, |h| ≤ 11 →
      (x 0 < collarHeight a.constantData.constants a.depth h ↔ a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x) * (1 / 2 - TubeModelGeometry.arctanSinh h / π) < a.constantData.shiftedHeight (a.pathGeometricChart s x)) ∧
      (x 0 = collarHeight a.constantData.constants a.depth h ↔ a.constantData.shiftedHeight (a.pathGeometricChart s x) = a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x) * (1 / 2 - TubeModelGeometry.arctanSinh h / π))) ∧
    (∀ t, t ≤ a.depth / 10 ^ 7 → (t < logConformalFactor a.constantData.constants a.constantData.gluing x ↔ a.lengthOffset + t < BubblingData.height (a.pathGeometricChart s x))) ∧
    (logConformalFactor a.constantData.constants a.constantData.gluing x ≤ a.depth / 10 ^ 7 → BubblingData.height (a.pathGeometricChart s x) = a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x)) ∧
  (∀ p, 1 ≤ p → a.constantData.widthOfDepth p 0 = a.constantData.fullWidth * a.depth ^ 3) ∧ (∀ p b, p ≤ 0 → a.constantData.widthOfDepth p b = a.constantData.fullWidth) ∧
  (∀ p b, 0 ≤ b → a.lengthOffset + b ≤ a.constantData.kappa * √a.depth → a.constantData.widthOfDepth p b = a.constantData.widthOfDepth p 0) ∧
  ∀ σ ∈ Icc 0 (a.deformationTime + 1), ∀ z ∈ a.constantData.gluing.cuspComplementBoundedLog, (fderiv ℝ (a.constantData.baseData.baseData σ).coord z).IsInvertible
def GeometricPropertiesForAdmissible : Prop := HoldsForAdmissibleData fun a _ => GeometricProperties a

def CollarChartValues (a : DeformationData) : Prop := ∀ s, ∀ y ∈ truncatedSlab 11,
  BubblingData.height (a.pathGeometricChart s (a.collar.collarChart y)) = a.constantData.widthOfDepth (DeformationData.widthParameter s) 0 * (1 / 2 - TubeModelGeometry.arctanSinh (y 2) / π) ∧
    a.geometricHeight (DeformationData.widthParameter s) (a.pathGeometricChart s (a.collar.collarChart y)) = y 2 ∧ a.InStrip (a.foldValue s) 0 0 (secondComplexCoordinate (a.collar.collarChart y)) ∧
    a.constantData.stripCoord (a.foldValue s) 0 0 (a.collar.collarChart y) = y 0 ∧
    (∀ t ∈ Icc (BubblingData.height (a.pathGeometricChart s (a.collar.collarChart y)) / 4) (4 * BubblingData.height (a.pathGeometricChart s (a.collar.collarChart y))), a.schedule s t = a.foldValue s) ∧
    a.depth / 10 ^ 6 ≤ logConformalFactor a.constantData.constants a.constantData.gluing (a.collar.collarChart y) ∧ a.geometricCutoff s (a.pathGeometricChart s (a.collar.collarChart y)) = 1
def CollarChartValuesForAdmissible : Prop := HoldsForAdmissibleData fun a _ => CollarChartValues a

def DeformationData.stripHeightPoint (a : DeformationData) (j k : ℤ) (x : RealFourSpace) : ℂ := ⟨a.constantData.stripCoord (a.deformationTime + 1) j k x, a.geometricHeight (-1) (a.pathGeometricChart 1 x)⟩
def RadiusCutoffStripFormula (a : DeformationData) : Prop := ∀ x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing,
  (∀ j k, a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x) → a.constantData.baseData.depth (secondComplexCoordinate x) = 0 ∧ IsSmoothNear (a.stripHeightPoint j k) x ∧
    (∀ᶠ y in 𝓝 x, a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate y)) ∧ a.radius x = ‖a.stripHeightPoint j k x‖ ∧ a.prongCutoff x = TubeModelGeometry.outerCutoff (a.stripHeightPoint j k x) ∧
    -(TubeModelGeometry.invTubeRadius / 2) < (a.stripHeightPoint j k x).im ∧
    BubblingData.height (a.pathGeometricChart 1 x) = a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh (a.stripHeightPoint j k x).im / π)) ∧
  ((∀ j k, ¬ a.InStrip (a.deformationTime + 1) j k (secondComplexCoordinate x)) → ∀ᶠ y in 𝓝 x, a.defaultRadius ≤ a.radius y ∧ a.prongCutoff y = 1) ∧
  (4 ≤ a.radius x → a.prongCutoff x = 1) ∧
  (logConformalFactor a.constantData.constants a.constantData.gluing x ≤ a.depth ^ (1 / 2 : ℝ) → a.defaultRadius ≤ a.radius x) ∧
  (x ∈ a.domainAwayFromTube → ∀ x' ∈ a.domainAwayFromTube, IsDeckOrFoldRelated a.constantData.gluing x x' → a.radius x' = a.radius x ∧ a.prongCutoff x' = a.prongCutoff x)
def RadiusCutoffStripFormulaForAdmissible : Prop := HoldsForAdmissibleData fun a _ => RadiusCutoffStripFormula a

def TimeFunctionSmooth (a : DeformationData) : Prop := ContDiffOn ℝ ∞ a.initialTimeFunction a.domainAwayFromTube ∧ ContDiffOn ℝ ∞ a.terminalTimeFunction a.domainAwayFromTube ∧ ContDiffOn ℝ ∞ a.prongCutoff a.domainAwayFromTube ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => a.timeFunction z.1 z.2) (univ ×ˢ a.domainAwayFromTube) ∧ ∀ s, ContDiffOn ℝ ∞ (a.cutoff s) a.domainAwayFromTube
def TimeFunctionSmoothForAdmissible : Prop := HoldsForAdmissibleData fun a _ => TimeFunctionSmooth a
def TimeFunctionRelationInvariant (a : DeformationData) : Prop := ∀ s, ∀ x ∈ a.domainAwayFromTube, ∀ x' ∈ a.domainAwayFromTube, IsDeckOrFoldRelated a.constantData.gluing x x' →
  a.timeFunction s x = a.timeFunction s x' ∧ a.cutoff s x = a.cutoff s x'
def TimeFunctionRelationInvariantForAdmissible : Prop := HoldsForAdmissibleData fun a _ => TimeFunctionRelationInvariant a
def TimeFunctionValues (a : DeformationData) : Prop :=
  (∀ s, ∀ x ∈ a.domainAwayFromTube, 0 ≤ a.cutoff s x ∧ a.cutoff s x ≤ 1 ∧ (-2 ≤ a.timeFunction s x → a.cutoff s x = 1) ∧
    (logConformalFactor a.constantData.constants a.constantData.gluing x < 2 * sixteenthRoot a.depth ∨ 2 / 5 * a.depth < a.constantData.baseData.depth (secondComplexCoordinate x) → a.timeFunction s x = a.baseTime s ∧ a.cutoff s x = 1)) ∧
  (∀ s, ∀ y ∈ prongChartDomain, 3 < evenCoordsNorm y → a.timeFunction s (a.collar.collarChart y) = -9 / 2 ∧ a.cutoff s (a.collar.collarChart y) = TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex y)) ∧
  ∀ s, ∃ x ∈ a.domainAwayFromTube, 0 ≤ a.timeFunction s x
def TimeFunctionValuesForAdmissible : Prop := HoldsForAdmissibleData fun a _ => TimeFunctionValues a

def ExactCoordsCarryFrame (a : DeformationData) : Prop := ∀ s (ψ : RealFourSpace → RealFourSpace) (y : RealFourSpace), IsSmoothNear ψ y → 3 < evenCoordsNorm y → -(TubeModelGeometry.invTubeRadius / 2) < y 2 →
  ψ y ∈ a.domainAwayFromTube → (∀ᶠ t in 𝓝 (BubblingData.height (a.pathGeometricChart s (ψ y))), a.schedule s t = a.foldValue s) →
  (2 * a.constantData.kappa * a.depth < BubblingData.height (a.pathGeometricChart s (ψ y)) ∨ DeformationData.widthParameter s ≤ 0) →
  (∀ᶠ y' in 𝓝 y, ψ y' 1 = y' 3 ∧ a.InStrip (a.foldValue s) 0 0 (secondComplexCoordinate (ψ y')) ∧
    (a.constantData.baseData.baseData (a.foldValue s)).coord (secondComplexCoordinate (ψ y')) =
      2 * ((TubeModelGeometry.arctanSinh (y' 0) / a.periodScale s : ℝ) + (y' 1 + 2 / 3 * TubeModelGeometry.argStep (y' 0) : ℝ) * Complex.I) ∧
    BubblingData.height (a.pathGeometricChart s (ψ y')) = a.constantData.widthOfDepth (DeformationData.widthParameter s) 0 * (1 / 2 - TubeModelGeometry.arctanSinh (y' 2) / π)) →
  CarriesFrameFunctionAt (TubeModelGeometry.adaptedFrame (-1) (a.periodScale s) (a.angularPeriod s)) (a.pulledBackFrame s) (fun _ => a.productOffsetAlongPath s) (a.pulledBackLogVolumeRatio s) ψ 1 y
def ExactCoordsCarryFrameForAdmissible : Prop := HoldsForAdmissibleData fun a _ => ExactCoordsCarryFrame a

def EndpointChartCoords (a : DeformationData) (ψ : RealFourSpace → RealFourSpace) : Prop := (∀ y ∈ prongChartDomain, ψ y = a.collar.collarChart y) ∧
  ∀ y ∈ truncatedSlab a.defaultRadius, IsSmoothNear ψ y ∧ ψ y ∈ domainWithoutTube a.constantData.constants a.constantData.gluing ∧ ψ y 1 = y 3 ∧ a.InStrip (a.deformationTime + 1) 0 0 (secondComplexCoordinate (ψ y)) ∧
    (a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate (ψ y)) = 2 * ((TubeModelGeometry.arctanSinh (y 0) / a.periodScale 1 : ℝ) + (y 1 + 2 / 3 * TubeModelGeometry.argStep (y 0) : ℝ) * Complex.I) ∧
    BubblingData.height (a.pathGeometricChart 1 (ψ y)) = a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh (y 2) / π) ∧ a.radius (ψ y) = evenCoordsNorm y
def ExistsEndpointChartCoordsForAdmissible : Prop := HoldsForAdmissibleData fun a _ => ∃ ψ, EndpointChartCoords a ψ
def EndpointCoordsImplyEndpointChart : Prop := HoldsForAdmissibleData fun a _ => ∀ ψ, EndpointChartCoords a ψ → IsEndpointChart a ψ

end MonopoleEquations.BubbleGluing
