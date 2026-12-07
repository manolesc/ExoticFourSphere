import MonopoleEquations.NeckMetricEstimates.BubblingHypotheses
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

structure ScaledChart where
  bubblingData : BubblingData
  initialParameter : ℝ
  parameterWindow : Set ℝ
  slope : ℝ
  complexChart : ℂ → ℂ
  complexCoordinate : ℝ × ℂ → ℂ
  phaseMap : ℝ × ℂ → ℂ
  heightFunction : ℝ × ℂ → ℝ
  depthFunction : ℝ × ℂ → ℝ
  localKappa : ℂ → ℝ
  exponent : ℝ
  center : RealFourSpace
  scale : ℝ

namespace ScaledChart
variable (I : ScaledChart)
def centerHeight : ℝ := BubblingData.height I.center
def centreBaseDepth : ℝ := I.bubblingData.baseDepth I.center
def baseChartData (σ : ℝ) : BubblingData := I.bubblingData.withBaseData (chartBaseData I.complexCoordinate I.phaseMap I.heightFunction I.localKappa σ) (I.bubblingData.baseData.depth ∘ I.complexChart)
def localChart (ξ : RealFourSpace) : RealFourSpace :=
  let η : ℂ := I.scale * (realFourSpaceToComplexPair ξ).2
  complexPairToRealFourSpace ((realFourSpaceToComplexPair I.center).1 + I.scale * I.centerHeight * (realFourSpaceToComplexPair ξ).1 - (I.phaseMap (I.initialParameter, η) - I.phaseMap (I.initialParameter, 0)) -
    (I.localKappa η - I.localKappa 0 : ℝ) * Complex.I, η)
def chartMap : RealFourSpace → RealFourSpace := BubblingData.baseMapLift I.complexChart ∘ I.localChart
def scaling : RealFourSpace →L[ℝ] RealFourSpace := realMatrixActionCLM !![I.scale * I.centerHeight, 0; 0, I.scale]
def scalingInv : RealFourSpace →L[ℝ] RealFourSpace := realMatrixActionCLM !![(I.scale * I.centerHeight)⁻¹, 0; 0, I.scale⁻¹]
def scaledCoframe (z : ℝ × RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace := I.scalingInv ∘L (I.baseChartData z.1).coframe 0 (I.localChart z.2) ∘L fderiv ℝ I.localChart z.2
def scaledWidthShiftedCoframe (z : ℝ × RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace := I.scalingInv ∘L (I.baseChartData z.1).widthShiftedCoframe I.exponent 0 (I.localChart z.2) ∘L fderiv ℝ I.localChart z.2
def scaledPotential (z : ℝ × RealFourSpace) : ℝ := (I.baseChartData z.1).potential I.exponent 0 (I.localChart z.2) + 2 * Real.log (I.scale ^ 2 * I.centerHeight)
def scaledComplexSecondDerivMatrix (z : ℝ × RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace := I.scaling ∘L (I.baseChartData z.1).complexSecondDerivMatrix I.exponent 0 (I.localChart z.2) ∘L I.scaling
def scaledBlendedMetricMatrix (z : ℝ × RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace := I.scaling ∘L (I.baseChartData z.1).blendedMetricMatrix I.exponent 0 (I.localChart z.2) ∘L I.scaling
def chartLogVolumeRatio (z : ℝ × RealFourSpace) : ℝ := (I.baseChartData z.1).logVolumeRatio I.exponent 0 (I.localChart z.2)
def domain : Set (ℝ × RealFourSpace) := I.parameterWindow ×ˢ ball 0 1
structure IsAdmissible (κ A CB r : ℝ) : Prop where
  numericalHypotheses_and_params_eq : I.bubblingData.NumericalHypotheses ∧ I.bubblingData.kappa = κ ∧ I.bubblingData.constants.lengthOffset = A ∧ I.scale = r
  baseChart : AdaptedChart I.bubblingData.constants I.bubblingData.gluing I.bubblingData.baseData CB I.initialParameter I.parameterWindow (realFourSpaceToComplexPair I.center).2 I.slope I.complexChart I.complexCoordinate I.phaseMap I.heightFunction I.depthFunction I.localKappa
  time_mem_window : I.initialParameter ∈ I.parameterWindow
  depth_bounds_and_isOpen : (∀ z ∈ I.bubblingData.gluing.cuspComplement, 0 ≤ I.bubblingData.baseData.depth z ∧ I.bubblingData.baseData.depth z ≤ I.bubblingData.gluing.depth / 2 ∧ IsSmoothNear I.bubblingData.baseData.depth z) ∧ IsOpen I.bubblingData.gluing.cuspComplement
  height_ge_and_shiftedHeight_le : 2 * I.bubblingData.gluing.depth ^ (1 / 20 : ℝ) ≤ I.centerHeight ∧ I.bubblingData.shiftedHeight I.center ≤ 51 / 100 * I.bubblingData.widthAt I.exponent I.center
  constant_div_radius_le : 10 * CB / r ≤ I.bubblingData.gluing.depth ^ (1 / 20 : ℝ)
def IsUniformlyPositiveOnImage (c : ℝ) : Prop := ∀ σ ∈ I.parameterWindow, ∀ ξ ∈ ball (0 : RealFourSpace) 1, (I.baseChartData σ).IsUniformlyPositive I.exponent 0 (I.localChart ξ) c
end ScaledChart
abbrev AdmissibleChart (κ A CB r : ℝ) : Type := {I : ScaledChart // I.IsAdmissible κ A CB r}

def ChartMapScalarBounds : Prop := ∀ κ A CB : ℝ, 1 ≤ CB → ∀ᶠ r in 𝓝[>] (0 : ℝ),
  ((∀ I : AdmissibleChart κ A CB r, I.1.chartMap 0 = I.1.center ∧ ContDiffOn ℝ ∞ I.1.localChart (ball 0 1) ∧
    ContDiffOn ℝ ∞ I.1.chartMap (ball 0 1) ∧ MapsTo I.1.chartMap (ball 0 1) (I.1.bubblingData.gluingRegion I.1.exponent) ∧ ∀ ξ ∈ ball (0 : RealFourSpace) 1,
      |BubblingData.height (I.1.chartMap ξ) / I.1.centerHeight - 1| ≤ 2 * r ∧ (fderiv ℝ I.1.localChart ξ).IsInvertible ∧ (realFourSpaceToComplexPair (I.1.localChart ξ)).2 ∈ ball (0 : ℂ) 1 ∧
      (∀ σ ∈ I.1.parameterWindow, (I.1.baseChartData σ).IsRegularPoint I.1.exponent 0 (I.1.localChart ξ)) ∧ (∀ a, IsSmoothNear (I.1.bubblingData.logScales I.1.exponent a ∘ I.1.chartMap) ξ ∧
        ‖fderiv ℝ (I.1.bubblingData.logScales I.1.exponent a ∘ I.1.chartMap) ξ‖ ≤ 1 / 10 ^ 6 ∧
        |I.1.bubblingData.logScales I.1.exponent a (I.1.chartMap ξ) - I.1.bubblingData.logScales I.1.exponent a I.1.center| ≤ 1 / 10 ^ 6)) ∧
  (∀ a, HasUniformDerivBounds 14 (fun _ : AdmissibleChart κ A CB r => ball (0 : RealFourSpace) 1) 1
    fun I ξ => I.1.bubblingData.logScales I.1.exponent a (I.1.chartMap ξ) - I.1.bubblingData.logScales I.1.exponent a I.1.center) ∧
  HasUniformDerivBounds 14 (fun _ : AdmissibleChart κ A CB r => ball (0 : RealFourSpace) 1) 1 (fun I ξ => I.1.bubblingData.interpolationWeight I.1.exponent (I.1.chartMap ξ)) ∧
  HasUniformDerivBounds 14 (fun _ : AdmissibleChart κ A CB r => ball (0 : RealFourSpace) 1) 1 (fun I ξ => I.1.bubblingData.widthCutoff I.1.exponent (I.1.chartMap ξ)) ∧
  HasUniformDerivBounds 14 (fun _ : AdmissibleChart κ A CB r => ball (0 : RealFourSpace) 1) 1
    (fun I ξ => I.1.bubblingData.potentialPerturbation I.1.exponent (BubblingData.height (I.1.chartMap ξ), I.1.bubblingData.baseDepth (I.1.chartMap ξ)) + 2 * Real.log I.1.centerHeight))

def ChartCoframePotentialBounds : Prop := ∀ κ A CB : ℝ, 1 ≤ CB → ∀ᶠ r in 𝓝[>] (0 : ℝ),
  (HasUniformDerivBounds 13 (fun I : AdmissibleChart κ A CB r => I.1.domain) 1 (fun I => I.1.scaledCoframe) ∧
  HasUniformDerivBounds 13 (fun I : AdmissibleChart κ A CB r => I.1.domain) 1 (fun I => I.1.scaledWidthShiftedCoframe) ∧
  HasUniformDerivBounds 14 (fun I : AdmissibleChart κ A CB r => I.1.domain) 1 (fun I => I.1.scaledPotential) ∧
  (∃ c > 0, ∀ I : AdmissibleChart κ A CB r, ∀ z ∈ I.1.domain, ∀ v, c * ‖v‖ ≤ ‖I.1.scaledCoframe z v‖ ∧ c * ‖v‖ ≤ ‖I.1.scaledWidthShiftedCoframe z v‖) ∧
  ∀ I : AdmissibleChart κ A CB r, (∀ ξ ∈ ball (0 : RealFourSpace) 1, I.1.scaledCoframe (I.1.initialParameter, ξ) = 1) ∧ ∀ z ∈ I.1.domain,
    (∀ᶠ w in 𝓝 z, I.1.scaledComplexSecondDerivMatrix w = coframeComplexSecondDeriv (fun y => I.1.scaledCoframe (w.1, y)) (fun y => I.1.scaledPotential (w.1, y)) w.2) ∧
    ∃ Φ, IsCoordinatePrimitive (fun y => I.1.scaledCoframe (z.1, y)) Φ z.2)

def ChartMetricMatrixBounds : Prop := ∀ κ A CB : ℝ, 1 ≤ CB → ∀ᶠ r in 𝓝[>] (0 : ℝ),
  (HasUniformDerivBounds 12 (fun I : AdmissibleChart κ A CB r => I.1.domain) 1 (fun I => I.1.scaledBlendedMetricMatrix) ∧ ∀ c > 0,
  HasUniformDerivBounds 12 (fun I : {I : AdmissibleChart κ A CB r // I.1.IsUniformlyPositiveOnImage c} => I.1.1.domain) 1 (fun I => I.1.1.chartLogVolumeRatio) ∧
  ∃ c' > 0, ∀ I : AdmissibleChart κ A CB r, I.1.IsUniformlyPositiveOnImage c → ∀ z ∈ I.1.domain, I.1.scaledBlendedMetricMatrix z ∈ posDefComplexLinearOperators ∧ ∀ v, c' * ‖v‖ ^ 2 ≤ ⟪I.1.scaledBlendedMetricMatrix z v, v⟫)

def ChartMultiplicityBounds : Prop := ∀ κ A CB : ℝ, 1 ≤ CB → ∀ᶠ r in 𝓝[>] (0 : ℝ),
  ((∀ I : AdmissibleChart κ A CB r, ∃ n : ℕ, MultiplicityLe (Quot.mk I.1.bubblingData.DeckRelated ∘ I.1.chartMap) (ball 0 1) n ∧
    (n : ℝ) ≤ (1 + I.1.centerHeight) * I.1.slope) ∧
  (∀ I : AdmissibleChart κ A CB r, ∀ D, BaseGeometry I.1.bubblingData.constants I.1.bubblingData.gluing D I.1.bubblingData.baseData CB → I.1.bubblingData.baseData.deformationTime ≤ I.1.initialParameter → ∀ x ∈ ball (0 : RealFourSpace) 1, ∀ j k,
    |((I.1.bubblingData.baseData.baseData I.1.initialParameter).coord ((realFourSpaceToComplexPair (I.1.chartMap x)).2 + I.1.bubblingData.gluing.torusLattice j k)).re| < π / I.1.bubblingData.baseData.periodScale I.1.initialParameter - I.1.bubblingData.baseData.stripMargin →
      IsSmoothNear (I.1.bubblingData.stripCoord I.1.initialParameter j k ∘ I.1.chartMap) x ∧ ‖fderiv ℝ (I.1.bubblingData.stripCoord I.1.initialParameter j k ∘ I.1.chartMap) x‖ ≤ 1 / 10 ^ 6))

def ExistsQuasiCharts : Prop := ∀ κ A CB Ks c : ℝ, 1 ≤ Ks → ∃ C L₀ : ℝ, 1 ≤ C ∧ ∀ (K : BubblingData) D, K.StandingHypotheses D CB → K.UniformlyPositive c → K.kappa = κ →
  K.constants.lengthOffset = A → L₀ ≤ K.gluing.depth →
  (∀ p (sg : ℝ → ℝ), ContDiff ℝ ∞ sg → (∀ t, sg t ∈ Icc 0 (K.baseData.deformationTime + 1)) → ∀ x₀ : RealFourSpace, (realFourSpaceToComplexPair x₀).2 ∈ K.gluing.cuspComplementBoundedLog →
    2 * K.gluing.depth ^ (1 / 20 : ℝ) ≤ BubblingData.height x₀ → K.shiftedHeight x₀ ≤ 51 / 100 * K.widthAt p x₀ →
    (2 * (K.constants.lengthOffset + CB) ≤ K.constants.lengthOffset + K.baseDepth x₀ ∨ (∀ t ∈ Icc (BubblingData.height x₀ / 2) (2 * BubblingData.height x₀), sg t = sg (BubblingData.height x₀)) →
      K.HasQuasiChart p sg x₀ C CB True) ∧
    ((∀ t ∈ Icc (BubblingData.height x₀ / 2) (2 * BubblingData.height x₀), sg t ≤ K.baseData.deformationTime) →
      (∀ t ∈ Icc (1 / 2 : ℝ) 2, ∀ j, 1 ≤ j → j ≤ 15 → |iteratedDeriv j (fun t => sg (BubblingData.height x₀ * t)) t| ≤ Ks) →
      K.HasQuasiChart p sg x₀ C CB False))
def VolumeDensityBound : Prop := ∀ κ A CB c : ℝ, ∃ C L₀ : ℝ, 1 ≤ C ∧ ∀ (K : BubblingData) D, K.StandingHypotheses D CB → K.UniformlyPositive c → K.kappa = κ →
  K.constants.lengthOffset = A → L₀ ≤ K.gluing.depth → ∀ p, ∀ σ ∈ Icc 0 (K.baseData.deformationTime + 1), ∀ x : RealFourSpace, (realFourSpaceToComplexPair x).2 ∈ K.gluing.cuspComplementBoundedLog →
    2 * K.gluing.depth ^ (1 / 20 : ℝ) ≤ BubblingData.height x → K.shiftedHeight x ≤ 51 / 100 * K.widthAt p x → (K.frame p σ).volumeDensity x ≤
    C * (Real.exp ((K.baseData.baseData σ).logDensity (realFourSpaceToComplexPair x).2) * |(fderiv ℝ (K.baseData.baseData σ).coord (realFourSpaceToComplexPair x).2).det|) / BubblingData.height x ^ 2
def StandingHypothesesConsequences : Prop := ∀ (K : BubblingData) D CB, K.StandingHypotheses D CB →
  (∀ z ∈ K.gluing.cuspComplement, 0 ≤ K.baseData.depth z ∧ K.baseData.depth z ≤ K.gluing.depth / 2 ∧ IsSmoothNear K.baseData.depth z ∧ (∀ σ, IsRegularFibreDataAt (K.baseData.baseData σ) z) ∧
    (K.baseData.depth z ≠ 0 → ∃ j k, z ∈ K.gluing.latticeDiskRegion j k) ∧ (K.baseData.depth z ≤ K.gluing.depth / 3 → z ∈ K.gluing.cuspComplementBoundedLog)) ∧
  ∀ p σ, ∀ x ∈ K.gluingRegion p, K.IsRegularPoint p σ x

end MonopoleEquations.BubbleGluing
