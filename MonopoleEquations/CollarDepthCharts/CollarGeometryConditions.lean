import MonopoleEquations.CollarDepthCharts.BoundedGeometryChartProperties
open scoped ContDiff Topology Real ComplexConjugate Manifold ENNReal
open Set Metric Filter FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations.BubbleGluing

def SmoothnessCondition (a : DeformationData) : Prop := ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => a.pulledBackFrame z.1 z.2) (univ ×ˢ a.domainAwayFromTube) ∧
  (∀ s, ∀ x ∈ a.domainAwayFromTube, (a.pulledBackFrame s x).IsInvertible) ∧ ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => a.pulledBackLogVolumeRatio z.1 z.2) (univ ×ˢ a.domainAwayFromTube) ∧
  ∀ s, ∀ x ∈ a.domainAwayFromTube, (∀ᶠ y in 𝓝 x, frameChangeDerivative (a.pulledBackFrame s) (a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s)) (a.pathGeometricChart s) y = 1) ∧
    (a.pulledBackFrame s).volumeDensity x = (a.constantData.frameOfSchedule (DeformationData.widthParameter s) (a.schedule s)).volumeDensity (a.pathGeometricChart s x) * (fderiv ℝ (a.pathGeometricChart s) x).det
def SmoothnessConditionHolds : Prop := HoldsForAdmissibleData fun a _ => SmoothnessCondition a

def InvarianceCondition (a : DeformationData) : Prop := ∀ x ∈ a.domainAwayFromTube, ∀ x' ∈ a.domainAwayFromTube, IsDeckOrFoldRelated a.constantData.gluing x x' → ∃ φ sg, φ x = x' ∧
  (∀ᶠ y in 𝓝 x, IsDeckOrFoldRelated a.constantData.gluing y (φ y)) ∧ ∀ s, CarriesFrameFunctionAt (a.pulledBackFrame s) (a.pulledBackFrame s) (a.pulledBackLogVolumeRatio s) (a.pulledBackLogVolumeRatio s) φ sg x
def InvarianceConditionHolds : Prop := HoldsForAdmissibleData fun a _ => InvarianceCondition a

def TubePotentialModelCondition (a : DeformationData) : Prop := ∀ x ∈ a.domainAwayFromTube, ∀ b, a.constantData.gluing.HasExtendedCoverCoords (expChart x) b → b.2 ∈ modelFrameRegion a.constantData.constants a.constantData.gluing 2 (2 / 5) →
  ∃ D, ∃ p ∈ a.constantData.constants.deepLocus D, ∃ φ sg, tubeChart a.constantData.constants.parameters D p = b.2 ∧ 3 * errorZoneDepth a.constantData.gluing.depth < tubeLogWeight a.constantData.constants.initialDepth D p ∧ φ x = complexPairToRealFourSpace p ∧
    (∀ᶠ y in 𝓝 x, a.constantData.gluing.HasExtendedCoverCoords (expChart y) (b.1, tubeChart a.constantData.constants.parameters D (realFourSpaceToComplexPair (φ y)))) ∧ ∀ s,
      CarriesFrameFunctionAt (a.pulledBackFrame s) (potentialFrame (a.constantData.constants.tubeModelPotential (scaleParameter a.constantData.constants a.constantData.gluing.depth) D ∘ realFourSpaceToComplexPair)) (a.pulledBackLogVolumeRatio s)
        (potentialLogVolume (a.constantData.constants.tubeModelPotential (scaleParameter a.constantData.constants a.constantData.gluing.depth) D ∘ realFourSpaceToComplexPair)) φ sg x
def TubePotentialModelConditionHolds : Prop := HoldsForAdmissibleData fun a _ => TubePotentialModelCondition a

def ProngChartCondition (a : DeformationData) : Prop := ∀ y ∈ prongChartDomain, 3 < evenCoordsNorm y → ∃ sg, ∀ s,
  CarriesFrameFunctionAt (TubeModelGeometry.adaptedFrame (-1) (a.periodScale s) (a.angularPeriod s)) (a.pulledBackFrame s) (fun _ => a.productOffsetAlongPath s) (a.pulledBackLogVolumeRatio s) a.collar.collarChart sg y
def ProngChartConditionHolds : Prop := HoldsForAdmissibleData fun a _ => ProngChartCondition a

def ConstantInequalities (a : DeformationData) : Prop := (∀ s ∈ Icc (0 : ℝ) 1, 0 < a.weight s ∧ a.weight s ≤ a.constantData.gluing.depth⁻¹ ∧ 0 ≤ a.cutoffWeight s ∧
    Real.exp (-(errorZoneDepth a.constantData.gluing.depth / 10)) + a.cutoffWeight s + a.baseConstant * (a.periodScale s * a.angularPeriod s) ≤ a.eta * a.weight s ∧
    (-2 ≤ a.baseTime s → a.weight s * (a.baseConstant * a.constantData.gluing.depth ^ 2) ≤ 1)) ∧ a.baseTime 0 = -9 / 2 ∧
  (a.theta⁻¹ + 20 ≤ a.radiusOffset ∧ a.radiusOffset + 10 ≤ a.defaultRadius) ∧
  (a.periodScale 1 ≤ a.theta ∧ a.angularPeriod 1 ≤ a.theta ∧ a.periodScale 1 * a.angularPeriod 1 ≤ a.theta * a.weight 1 ∧ a.cutoffWeight 1 = 0) ∧
  (a.timeOfRadius (a.theta⁻¹ + 15) = -9 / 2 ∧ a.timeOfRadius 0 = -9 / 2) ∧ a.capRadius + 1 < a.baseTime 1
def ConstantInequalitiesHold : Prop := HoldsForAdmissibleData fun a _ => ConstantInequalities a

def AdmissibleChartsCondition (a : DeformationData) (C' : ℝ) : Prop := ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ a.innerRegion, a.timeFunction s x ≤ a.capRadius ∨ s = 0 → ∀ R',
  AdmissibleChartAt a.domainAwayFromTube (Quot.mk (IsDeckOrFoldRelated a.constantData.gluing)) (a.pulledBackFrame s) (a.pulledBackLogVolumeRatio s) 1 (a.timeFunction s) (a.cutoff s) (fun _ => True) x C' R' (a.weight s) 0
def UniformQuotientBound : Prop := HoldsForAdmissibleData AdmissibleChartsCondition

def VolumeDecayInGeometricChart (a : DeformationData) (C' : ℝ) : Prop := ∀ (s t₀ b : ℝ), 1 ≤ t₀ → 0 ≤ b →
  let D : Set RealFourSpace := {x | x ∈ a.innerRegion ∧ secondComplexCoordinate x ∈ a.constantData.baseData.exceptionalSet ∧ x 1 ∈ Ico 0 (2 * π) ∧ t₀ ≤ BubblingData.height (a.pathGeometricChart s x) ∧
    b ≤ a.constantData.baseData.depth (secondComplexCoordinate x)}
  MeasurableSet D ∧ ∫⁻ x in D, ENNReal.ofReal ((a.pulledBackFrame s).volumeDensity x) ≤ ENNReal.ofReal (C' / (t₀ * (1 + b)))
def UniformVolumeDecayInGeometricChart : Prop := HoldsForAdmissibleData VolumeDecayInGeometricChart

def VolumeBoundOnFundamentalDomains (a : DeformationData) (C' : ℝ) : Prop := ∀ s ∈ Icc (0 : ℝ) 1, ∃ D D' : Set RealFourSpace, MeasurableSet D ∧ MeasurableSet D' ∧
  D ⊆ a.domainAwayFromTube ∧ D' ⊆ a.domainAwayFromTube ∧ (∀ x ∈ a.innerRegion, ∃ x' ∈ D, IsDeckOrFoldRelated a.constantData.gluing x x') ∧
  (∀ x ∈ a.innerRegion, a.cutoff s x ≠ 1 → ∃ x' ∈ D', IsDeckOrFoldRelated a.constantData.gluing x x') ∧
  ∫⁻ x in D, ENNReal.ofReal ((a.pulledBackFrame s).volumeDensity x) ≤ ENNReal.ofReal C' ∧
  ∫⁻ x in D', ENNReal.ofReal ((a.pulledBackFrame s).volumeDensity x) ≤ ENNReal.ofReal (a.cutoffWeight s)
def UniformVolumeBoundOnFundamentalDomains : Prop := HoldsForAdmissibleData VolumeBoundOnFundamentalDomains

def IsEndpointChart (a : DeformationData) (ψ : RealFourSpace → RealFourSpace) : Prop := (∀ y ∈ prongChartDomain, ψ y = a.collar.collarChart y) ∧
  (∀ y ∈ truncatedSlab a.defaultRadius, IsSmoothNear ψ y ∧ ψ y ∈ domainWithoutTube a.constantData.constants a.constantData.gluing ∧ ψ y 1 = y 3 ∧ a.InStrip (a.deformationTime + 1) 0 0 (secondComplexCoordinate (ψ y)) ∧
    (a.constantData.baseData.baseData (a.deformationTime + 1)).coord (secondComplexCoordinate (ψ y)) = 2 * ((TubeModelGeometry.arctanSinh (y 0) / a.periodScale 1 : ℝ) + (y 1 + 2 / 3 * TubeModelGeometry.argStep (y 0) : ℝ) * Complex.I) ∧
    BubblingData.height (a.pathGeometricChart 1 (ψ y)) = a.constantData.fullWidth * (1 / 2 - TubeModelGeometry.arctanSinh (y 2) / π) ∧ a.radius (ψ y) = evenCoordsNorm y) ∧
  (∀ y ∈ truncatedSlab a.defaultRadius, ∀ m n : ℤ, IsDeckRelated a.constantData.gluing (ψ y) (ψ (TubeModelGeometry.angleShift (m * (2 * π)) (n * (2 * π)) y))) ∧
  (∀ y ∈ truncatedSlab a.defaultRadius, TubeModelGeometry.negPlaneInvolution y ∈ truncatedSlab a.defaultRadius → IsDeckOrFoldRelated a.constantData.gluing (ψ y) (ψ (TubeModelGeometry.negPlaneInvolution y))) ∧
  (∀ y ∈ truncatedSlab a.defaultRadius, ∀ y' ∈ truncatedSlab a.defaultRadius, IsDeckOrFoldRelated a.constantData.gluing (ψ y) (ψ y') → ∃ m n : ℤ,
    y' = TubeModelGeometry.angleShift (m * (2 * π)) (n * (2 * π)) y ∨ y' = TubeModelGeometry.angleShift (m * (2 * π)) (n * (2 * π)) (TubeModelGeometry.negPlaneInvolution y)) ∧
  ∀ x ∈ a.domainAwayFromTube, a.timeFunction 1 x ≤ a.capRadius + 1 → ∃ y ∈ truncatedSlab a.defaultRadius, evenCoordsNorm y ≤ a.defaultRadius - 5 ∧ IsDeckOrFoldRelated a.constantData.gluing (ψ y) x
def ExistsEndpointChart : Prop := HoldsForAdmissibleData fun a _ => ∃ ψ, IsEndpointChart a ψ
def EndpointChartCarriesFrame : Prop := HoldsForAdmissibleData fun a _ => ∀ ψ, IsEndpointChart a ψ → ∀ y ∈ truncatedSlab a.defaultRadius, 3 < evenCoordsNorm y → ψ y ∈ a.domainAwayFromTube ∧ ∃ sg,
  CarriesFrameFunctionAt (TubeModelGeometry.adaptedFrame (-1) (a.periodScale 1) (a.angularPeriod 1)) (a.pulledBackFrame 1) (fun _ => a.productOffsetAlongPath 1) (a.pulledBackLogVolumeRatio 1) ψ sg y ∧
    a.timeFunction 1 (ψ y) = a.timeOfRadius (evenCoordsNorm y) ∧ a.cutoff 1 (ψ y) = TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex y)

def ExistsWideCollar : Prop := ∀ (c : ConstantChoice) (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily) (C : ℝ), 1 ≤ c.lengthOffset → 1000 * c.lengthOffset ≤ g.depth →
  BaseGeometry c g D B C → C ≤ g.depth → IsAdmissibleBaseDepth c g B.depth ∧ (∃ X : ExtendedCollar g, X.collarMap = D ∧ IsAdaptedExtendedCollar c X B.depth) ∧
    ∃ σ₁ ∈ Icc B.deformationTime (B.deformationTime + 1), B.periodScale σ₁ = g.depth⁻¹

def ExistsCollarGeometry : Prop := HoldsForAdmissibleData fun a C' => ∃ G : CollarGeometry a.constantData.constants a.constantData.gluing a.collar a.baseConstant C' a.capRadius a.eta, Nonempty (CollarEndChart G a.theta)

end MonopoleEquations.BubbleGluing
