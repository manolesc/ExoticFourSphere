import MonopoleEquations.CollarDepthCharts.HoldsForAdmissibleData
open scoped ContDiff Topology Real ComplexConjugate Manifold ENNReal
open Set Metric Filter FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations.BubbleGluing

def SmallOscillationOnCharts (a : DeformationData) : Prop := ∀ p sg x₀ kv φ e', IsBoundedGeometryChart a.constantData p sg x₀ a.constant a.boundConstant kv φ e' → ∀ ξ ∈ ball (0 : RealFourSpace) 1,
  (∀ i, |a.constantData.logScales p i (φ ξ) - a.constantData.logScales p i x₀| ≤ 1 / 10 ^ 6) ∧ 0 < BubblingData.height (φ ξ) ∧ 0 < a.lengthOffset + a.constantData.baseDepth (φ ξ) ∧
  0 < a.constantData.oppositeHeight p (φ ξ) ∧ 0 < a.constantData.widthAt p (φ ξ) ∧ secondComplexCoordinate (φ ξ) ∈ a.constantData.gluing.cuspComplement
def SmallOscillationOnChartsHolds : Prop := HoldsForAdmissibleData fun a _ => SmallOscillationOnCharts a

def LiftedChartMapsToDomain (a : DeformationData) : Prop := ∀ s, ∀ x ∈ a.innerRegion, ∀ kv φ e',
  IsBoundedGeometryChart a.constantData (DeformationData.widthParameter s) (a.schedule s) (a.pathGeometricChart s x) a.constant a.boundConstant kv φ e' → ∀ φ' : RealFourSpace → RealFourSpace, φ' 0 = x →
  ContinuousOn φ' (ball 0 1) → (∀ ξ ∈ ball (0 : RealFourSpace) 1, φ' ξ ∈ chartCuspComplement a.constantData.gluing ∧ a.pathGeometricChart s (φ' ξ) = φ ξ) →
  MapsTo φ' (ball 0 1) a.domainAwayFromTube
def LiftedChartMapsToDomainHolds : Prop := HoldsForAdmissibleData fun a _ => LiftedChartMapsToDomain a

def IsSmoothLiftedChart (a : DeformationData) (s : ℝ) (x : RealFourSpace) (φ φ' : RealFourSpace → RealFourSpace) : Prop := x ∈ a.innerRegion ∧ (∃ kv e',
  IsBoundedGeometryChart a.constantData (DeformationData.widthParameter s) (a.schedule s) (a.pathGeometricChart s x) a.constant a.boundConstant kv φ e') ∧ φ' 0 = x ∧ ContDiffOn ℝ ∞ φ' (ball 0 1) ∧
  MapsTo φ' (ball 0 1) a.domainAwayFromTube ∧ ∀ ξ ∈ ball (0 : RealFourSpace) 1, a.pathGeometricChart s (φ' ξ) = φ ξ
def CutoffGradientBounded : Prop := HoldsForAdmissibleData fun a C' => ∀ s x φ φ', IsSmoothLiftedChart a s x φ φ' → ‖fderiv ℝ (a.cutoff s ∘ φ') 0‖ ≤ C'
def InitialTimeGradientSmall : Prop := HoldsForAdmissibleData fun a _ => ∀ s x φ φ', IsSmoothLiftedChart a s x φ φ' → ∀ ξ ∈ ball (0 : RealFourSpace) 1,
  ‖fderiv ℝ (a.initialTimeFunction ∘ φ') ξ‖ ≤ (4 * a.constant)⁻¹
def TerminalTimeGradientSmall : Prop := HoldsForAdmissibleData fun a _ => ∀ s x φ φ', 5 / 6 ≤ s → IsSmoothLiftedChart a s x φ φ' → ∀ ξ ∈ ball (0 : RealFourSpace) 1,
  ‖fderiv ℝ (a.terminalTimeFunction ∘ φ') ξ‖ ≤ (4 * a.constant)⁻¹

def TimeFunctionLocalization (a : DeformationData) (C' : ℝ) : Prop := ∀ x ∈ a.domainAwayFromTube,
  (-2 ≤ a.initialTimeFunction x → a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x ≤ a.depth ^ (1 / 4 : ℝ) * Real.exp (a.constant * (a.capRadius + 4) + 1)) ∧
  (a.depth ^ (1 / 10 : ℝ) ≤ a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x → a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x ≤ a.depth ^ (1 / 4 : ℝ) →
    a.lengthOffset + a.constantData.baseData.depth (secondComplexCoordinate x) ≤ a.depthThreshold → a.initialTimeFunction x = a.capRadius + 2 ∧ a.terminalTimeFunction x = a.capRadius + 2) ∧ 1 ≤ C'
def TimeFunctionLocalizationHolds : Prop := HoldsForAdmissibleData TimeFunctionLocalization
def ExistsQuasiChartBelowCapRadius : Prop := HoldsForAdmissibleData fun a _ => ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ a.innerRegion, a.timeFunction s x ≤ a.capRadius ∨ s = 0 →
    ∃ kv, a.constantData.HasQuasiChart (DeformationData.widthParameter s) (a.schedule s) (a.pathGeometricChart s x) a.constant a.boundConstant kv ∧ ((∃ᶠ y in 𝓝 x, a.cutoff s y ≠ 0) →
      kv ∧ ∀ᶠ y in 𝓝 (a.pathGeometricChart s x), a.constantData.interpolationWeight (DeformationData.widthParameter s) y = 1)
def WeightTimesMultiplicityLeOne : Prop := HoldsForAdmissibleData fun a _ => ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ a.innerRegion,
  -2 ≤ a.timeFunction s x → ∀ (n : ℕ) (m : ℝ), (n : ℝ) ≤ (1 + BubblingData.height (a.pathGeometricChart s x)) * m →
    a.constantData.BaseMultiplicityBound a.boundConstant (a.schedule s (BubblingData.height (a.pathGeometricChart s x))) (secondComplexCoordinate x) m → a.weight s * (2 * n : ℕ) ≤ 1

end MonopoleEquations.BubbleGluing
