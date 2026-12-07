import MonopoleEquations.NeckMetricEstimates.HolomorphicAdaptedCharts
import MonopoleEquations.NeckMetricEstimates.CoframeComplexSecondDeriv
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations

def firstComplexCoord : RealFourSpace →L[ℝ] ℂ := Complex.ofRealCLM ∘L piLpProj ℝ 0 + Complex.I • (Complex.ofRealCLM ∘L piLpProj ℝ 1)
def secondComplexCoord : RealFourSpace →L[ℝ] ℂ := Complex.ofRealCLM ∘L piLpProj ℝ 2 + Complex.I • (Complex.ofRealCLM ∘L piLpProj ℝ 3)
def ofComplexCoords (l m : RealFourSpace →L[ℝ] ℂ) : RealFourSpace →L[ℝ] RealFourSpace :=
  piLpCLM ![Complex.reCLM ∘L l, Complex.imCLM ∘L l, Complex.reCLM ∘L m, Complex.imCLM ∘L m]
def CarriesFrameFunctionAtPoint (e e' : Frame) (f f' : RealFourSpace → ℝ) (φ : RealFourSpace → RealFourSpace) (sg : ℝ) (y : RealFourSpace) : Prop :=
  IsOrientedOrthogonalNormalizingIf (frameChangeDerivative e e' φ y) True ∧ complexStructureSign (frameChangeDerivative e e' φ y) = sg ∧ f y = f' (φ y)

namespace BubbleGluing
structure BubblingData where
  constants : ConstantChoice
  gluing : GluingData
  baseData : BaseDataFamily
  kappa : ℝ

def modelPotential (A M a b : ℝ) : ℝ := selfInteractionTerm A M⁻¹ a + selfInteractionTerm A M⁻¹ b + farInteractionTerm A M⁻¹ (a + b)

namespace BubblingData
variable (K : BubblingData)
def fullWidth : ℝ := 2 * K.gluing.depth + 2 * K.constants.lengthOffset
def widthExponent (p : ℝ) : ℝ := 3 * Real.log K.gluing.depth * smoothStep p
def parameterSwitch (p : ℝ) : ℝ := smoothStep (p + 1)
def widthOfDepth (p b : ℝ) : ℝ :=
  K.fullWidth * Real.exp (K.widthExponent p * smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2)))
def interpolatedPotential (p ah b : ℝ) : ℝ := (1 - smoothStep (ah / (K.kappa * K.gluing.depth) - 1)) * modelPotential K.constants.lengthOffset K.fullWidth (ah - K.constants.lengthOffset) b +
  smoothStep (ah / (K.kappa * K.gluing.depth) - 1) * modelPotential K.constants.lengthOffset (K.widthOfDepth p b) (ah - K.constants.lengthOffset) b
def potentialPerturbation (p : ℝ) (q : ℝ × ℝ) : ℝ := K.interpolatedPotential p q.1 q.2 - selfInteractionTerm K.constants.lengthOffset K.fullWidth⁻¹ q.2
def baseDepth (x : RealFourSpace) : ℝ := K.baseData.depth (realFourSpaceToComplexPair x).2
def height (x : RealFourSpace) : ℝ := -x 0
def widthAt (p : ℝ) (x : RealFourSpace) : ℝ := K.widthOfDepth p (K.baseDepth x)
def shiftedHeight (x : RealFourSpace) : ℝ := height x + K.baseDepth x / 2
def oppositeHeight (p : ℝ) (x : RealFourSpace) : ℝ := K.widthAt p x - K.baseDepth x - height x
def potential (p σ : ℝ) (x : RealFourSpace) : ℝ := (K.baseData.baseData σ).logDensity (realFourSpaceToComplexPair x).2 + K.potentialPerturbation p (height x, K.baseDepth x)
def coframe (σ : ℝ) (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  ofComplexCoords (firstComplexCoord + (K.baseData.baseData σ).phaseDifferential (realFourSpaceToComplexPair x).2 ∘L secondComplexCoord) (fderiv ℝ (K.baseData.baseData σ).coord (realFourSpaceToComplexPair x).2 ∘L secondComplexCoord)
def widthCutoff (p : ℝ) (x : RealFourSpace) : ℝ := smoothStep (5 * (K.shiftedHeight x / K.widthAt p x) - 2)
def widthShiftedCoframe (p σ : ℝ) (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  K.coframe σ x + ofComplexCoords (Complex.ofRealCLM ∘L (K.widthCutoff p x • fderiv ℝ (K.widthAt p) x)) 0
def depthCutoff (b : ℝ) : ℝ := smoothStep (Real.log ((K.constants.lengthOffset + b) / (K.kappa * √K.gluing.depth)) + 1) *
  smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) + 1)
def neckCutoff (p : ℝ) (x : RealFourSpace) : ℝ :=
  K.depthCutoff (K.baseDepth x) * smoothStep (height x / K.widthAt p x / K.kappa - 1) * smoothStep (K.oppositeHeight p x / K.widthAt p x / K.kappa - 1)
def interpolationWeight (p : ℝ) (x : RealFourSpace) : ℝ := 1 - parameterSwitch p * K.neckCutoff p x
def neckMetricMatrix (p σ : ℝ) (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  let l := (K.widthCutoff p x • fderiv ℝ (K.widthAt p) x - fderiv ℝ K.shiftedHeight x) ∘L (K.widthShiftedCoframe p σ x).inverse
  let b := fderiv ℝ K.baseDepth x ∘L (K.widthShiftedCoframe p σ x).inverse
  (K.widthAt p x ^ 2)⁻¹ • complexSymmProduct l l + ((K.constants.lengthOffset + K.baseDepth x) ^ 2)⁻¹ • complexSymmProduct b b
def complexSecondDerivMatrix (p σ : ℝ) : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace) := coframeComplexSecondDeriv (K.coframe σ) (K.potential p σ)
def blendedMetricMatrix (p σ : ℝ) (x : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace := K.interpolationWeight p x • K.complexSecondDerivMatrix p σ x + (1 - K.interpolationWeight p x) • K.neckMetricMatrix p σ x
def frame (p σ : ℝ) : Frame := frameOfMetric (K.widthShiftedCoframe p σ) (K.blendedMetricMatrix p σ)
def logVolumeRatio (p σ : ℝ) (x : RealFourSpace) : ℝ := K.interpolationWeight p x * halfLogDetSub (K.complexSecondDerivMatrix p σ) (K.potential p σ) x
def frameOfSchedule (p : ℝ) (sg : ℝ → ℝ) : Frame := fun x => K.frame p (sg (height x)) x
def logVolumeRatioOfSchedule (p : ℝ) (sg : ℝ → ℝ) (x : RealFourSpace) : ℝ := K.logVolumeRatio p (sg (height x)) x
def gluingRegion (p : ℝ) : Set RealFourSpace := {x | (realFourSpaceToComplexPair x).2 ∈ K.gluing.cuspComplement ∧ K.gluing.depth ^ (1 / 20 : ℝ) < height x ∧ K.shiftedHeight x < 11 / 20 * K.widthAt p x}
def deckTranslation (j k m : ℤ) (x : RealFourSpace) : RealFourSpace := x + complexPairToRealFourSpace (m * (2 * π * Complex.I), K.gluing.torusLattice j k)
def DeckRelated (x x' : RealFourSpace) : Prop := ∃ j k m, x' = K.deckTranslation j k m x
def foldMap (p : ℝ) (r : ℂ → ℂ) (x : RealFourSpace) : RealFourSpace := complexPairToRealFourSpace ((-K.oppositeHeight p x : ℝ) + x 1 * Complex.I, r (realFourSpaceToComplexPair x).2)
def tubeCoordHorizontalDeck (j : ℤ) (x : RealFourSpace) : RealFourSpace :=
  let y := (realFourSpaceToComplexPair x).2 - j * K.gluing.depth
  complexPairToRealFourSpace (Complex.exp (K.constants.lengthOffset + (realFourSpaceToComplexPair x).1) * ((Real.exp (rampedDepthCorrection K.constants.initialDepth .horizontalDeck (Complex.exp y)) : ℝ) *
    Complex.exp (-π * K.gluing.twists.areaTwist (K.gluing.areaCoord y.re) * Complex.I) * (unitVector (cutoffOneSubAtThreePoints (Complex.exp y)))⁻¹), Complex.exp y)
def tubeCoordHorizontalNeg (j k : ℤ) (x : RealFourSpace) : RealFourSpace :=
  let y := (realFourSpaceToComplexPair x).2 - K.gluing.torusLattice j k
  complexPairToRealFourSpace (conj (Complex.exp (K.constants.lengthOffset + (realFourSpaceToComplexPair x).1) * ((Real.exp (rampedDepthCorrection K.constants.initialDepth .horizontalNeg (K.gluing.twistedBaseCoord y)) : ℝ) *
    conj (unitVector (cutoffOneSubAtThreePoints (K.gluing.normalizedBaseCoord y)⁻¹)) * Complex.exp ((K.gluing.twists.radialTwist (logNorm (K.gluing.normalizedBaseCoord y)) / 2 : ℝ) * Complex.I))), K.gluing.twistedBaseCoord y)
def productCoord (p σ : ℝ) (x : RealFourSpace) : RealFourSpace :=
  complexPairToRealFourSpace ((K.baseData.baseData σ).coord (realFourSpaceToComplexPair x).2 / 2, (K.widthOfDepth p 0 / 2 - height x : ℝ) + x 1 * Complex.I)
def productOffset (p σ : ℝ) : ℝ := -K.baseData.offsetCoeff σ - 2 * Real.log (K.widthOfDepth p 0 * Real.sin (π * K.constants.lengthOffset / K.widthOfDepth p 0) / π)
def arsinhTanHalf (l t : ℝ) : ℝ := Real.arsinh (Real.tan (l * t / 2))
def stripCoord (σ : ℝ) (j k : ℤ) (x : RealFourSpace) : ℝ := arsinhTanHalf (K.baseData.periodScale σ) ((K.baseData.baseData σ).coord ((realFourSpaceToComplexPair x).2 + K.gluing.torusLattice j k)).re
def logScales (p : ℝ) : Fin 4 → RealFourSpace → ℝ := ![fun x => Real.log (height x), fun x => Real.log (K.constants.lengthOffset + K.baseDepth x),
  fun x => Real.log (K.oppositeHeight p x), fun x => Real.log (K.widthAt p x)]
def BaseMultiplicityBound (C σ : ℝ) (z : ℂ) (m : ℝ) : Prop :=
  m ≤ C * K.gluing.depth ∧ (K.baseData.depth z = 0 ∨ m ≤ C * (K.constants.lengthOffset + K.baseData.depth z)) ∨ K.baseData.deformationTime ≤ σ ∧ ∃ j k,
    |((K.baseData.baseData σ).coord (z + K.gluing.torusLattice j k)).re| ≤ π / K.baseData.periodScale σ - K.baseData.stripMargin ∧
    m ≤ C * (π / K.baseData.periodScale σ - |((K.baseData.baseData σ).coord (z + K.gluing.torusLattice j k)).re|)

def HasQuasiChart (p : ℝ) (sg : ℝ → ℝ) (x₀ : RealFourSpace) (C CB : ℝ) (kv : Prop) : Prop :=
  ∃ (φ : RealFourSpace → RealFourSpace) (e' : Frame), φ 0 = x₀ ∧ ContDiffOn ℝ ∞ φ (ball 0 1) ∧ MapsTo φ (ball 0 1) (K.gluingRegion p) ∧
    e'.IsSmoothOn (ball 0 1) ∧ (∀ x ∈ ball (0 : RealFourSpace) 1, IsOrientedOrthogonalNormalizingIf (frameChangeDerivative e' (K.frameOfSchedule p sg) φ x) True) ∧
    FrameBoundedOn e' (ball 0 1) 12 C ∧ IteratedFDerivBoundedOn (K.logVolumeRatioOfSchedule p sg ∘ φ) (ball 0 1) 12 C ∧
    (kv → (∀ᶠ y in 𝓝 x₀, K.interpolationWeight p y = 1) → e'.IsApproxParallelComplexStructureAt (K.logVolumeRatioOfSchedule p sg ∘ φ) 0 0) ∧
    (∃ (n : ℕ) (m : ℝ), MultiplicityLe (Quot.mk K.DeckRelated ∘ φ) (ball 0 1) n ∧ (n : ℝ) ≤ (1 + height x₀) * m ∧
      K.BaseMultiplicityBound CB (sg (height x₀)) (realFourSpaceToComplexPair x₀).2 m) ∧
    (∀ a, ContDiffOn ℝ ∞ (K.logScales p a ∘ φ) (ball 0 1) ∧
      IteratedFDerivBoundedOn (fun x => K.logScales p a (φ x) - K.logScales p a x₀) (ball 0 1) 12 C ∧
      ∀ x ∈ ball (0 : RealFourSpace) 1, ‖fderiv ℝ (K.logScales p a ∘ φ) x‖ ≤ 1 / 10 ^ 6) ∧
    ∀ σ, K.baseData.deformationTime ≤ σ → (∀ t ∈ Icc (height x₀ / 2) (2 * height x₀), sg t = σ) → ∀ x ∈ ball (0 : RealFourSpace) 1, ∀ j k,
      |((K.baseData.baseData σ).coord ((realFourSpaceToComplexPair (φ x)).2 + K.gluing.torusLattice j k)).re| < π / K.baseData.periodScale σ - K.baseData.stripMargin →
        IsSmoothNear (K.stripCoord σ j k ∘ φ) x ∧ ‖fderiv ℝ (K.stripCoord σ j k ∘ φ) x‖ ≤ 1 / 10 ^ 6
end BubblingData

structure GeometricChartProperties (K : BubblingData) (D : ℝ × ℝ → ℂ) (CB Ks C : ℝ) : Prop where
  isOpen_setOf_mem_gluingRegion : IsOpen {z : ℝ × RealFourSpace | z.2 ∈ K.gluingRegion z.1}
  frame_isSmoothNear : ∀ p σ, ∀ x ∈ K.gluingRegion p, IsSmoothNear (fun z : (ℝ × ℝ) × RealFourSpace => K.frame z.1.1 z.1.2 z.2) ((p, σ), x) ∧
    IsSmoothNear (fun z : (ℝ × ℝ) × RealFourSpace => K.logVolumeRatio z.1.1 z.1.2 z.2) ((p, σ), x) ∧ (K.frame p σ x).IsInvertible
  translate_mem_domain : ∀ p σ j k m, ∀ x ∈ K.gluingRegion p, K.deckTranslation j k m x ∈ K.gluingRegion p ∧
    CarriesFrameFunctionAtPoint (K.frame p σ) (K.frame p σ) (K.logVolumeRatio p σ) (K.logVolumeRatio p σ) (K.deckTranslation j k m) 1 x
  carry_of_isReflection : ∀ p σ σ', ∀ x ∈ K.gluingRegion p, 9 / 20 * K.widthAt p x < K.shiftedHeight x → ∀ z', K.gluing.IsReflection (realFourSpaceToComplexPair x).2 z' →
    CB + 1 ≤ K.baseDepth x ∨ (K.baseData.deformationTime ≤ σ ∧ σ' = σ ∧ ∀ θ n j k, |n| ≤ 1 → (realFourSpaceToComplexPair x).2 ≠ D (θ, n) + K.gluing.torusLattice j k) →
    ∃ r : ℂ → ℂ, r (realFourSpaceToComplexPair x).2 = z' ∧ IsSmoothNear r (realFourSpaceToComplexPair x).2 ∧ (∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, K.gluing.IsReflection y (r y)) ∧
      IsSmoothNear (K.foldMap p r) x ∧ ∀ᶠ y in 𝓝 x, K.foldMap p r y ∈ K.gluingRegion p ∧ ∀ τ τ', (τ = σ ∧ τ' = σ' ∨ CB + 1 ≤ K.baseDepth x) →
        CarriesFrameFunctionAtPoint (K.frame p τ) (K.frame p τ') (K.logVolumeRatio p τ) (K.logVolumeRatio p τ') (K.foldMap p r) (-1) y
  sheetChart_isSmoothNear : ∀ p j, ∀ x ∈ K.gluingRegion p, (realFourSpaceToComplexPair x).2 ∈ K.gluing.sheetRegion j → BubblingData.height x < K.kappa * K.gluing.depth → IsSmoothNear (K.tubeCoordHorizontalDeck j) x ∧
    CarriesFrameFunctionAtPoint (K.frame p 0) (potentialFrame (K.constants.tubeModelPotential (scaleParameter K.constants K.gluing.depth) .horizontalDeck ∘ realFourSpaceToComplexPair)) (K.logVolumeRatio p 0)
      (potentialLogVolume (K.constants.tubeModelPotential (scaleParameter K.constants K.gluing.depth) .horizontalDeck ∘ realFourSpaceToComplexPair)) (K.tubeCoordHorizontalDeck j) 1 x
  latticeDiskChart_isSmoothNear : ∀ p σ j k, ∀ x ∈ K.gluingRegion p, (realFourSpaceToComplexPair x).2 ∈ K.gluing.latticeDiskRegion j k → σ = 0 ∨ CB ≤ K.baseDepth x →
    BubblingData.height x < K.kappa * K.gluing.depth ∨ 3 * K.kappa * K.gluing.depth < K.constants.lengthOffset + K.baseDepth x → IsSmoothNear (K.tubeCoordHorizontalNeg j k) x ∧
    CarriesFrameFunctionAtPoint (K.frame p σ) (potentialFrame (K.constants.tubeModelPotential (scaleParameter K.constants K.gluing.depth) .horizontalNeg ∘ realFourSpaceToComplexPair)) (K.logVolumeRatio p σ)
      (potentialLogVolume (K.constants.tubeModelPotential (scaleParameter K.constants K.gluing.depth) .horizontalNeg ∘ realFourSpaceToComplexPair)) (K.tubeCoordHorizontalNeg j k) (-1) x
  exactStrip_of_abs_re_lt : ∀ p σ, K.baseData.deformationTime ≤ σ → ∀ x ∈ K.gluingRegion p, |((K.baseData.baseData σ).coord (realFourSpaceToComplexPair x).2).re| < π / K.baseData.periodScale σ - K.baseData.stripMargin →
    2 * K.kappa * K.gluing.depth < BubblingData.height x ∨ p ≤ 0 → IsSmoothNear (K.productCoord p σ) x ∧
    CarriesFrameFunctionAtPoint (K.frame p σ) (potentialFrame (TubeModelGeometry.logCosPotential (K.baseData.periodScale σ) (π / K.widthOfDepth p 0))) (K.logVolumeRatio p σ)
      (fun w => potentialLogVolume (TubeModelGeometry.logCosPotential (K.baseData.periodScale σ) (π / K.widthOfDepth p 0)) w + K.productOffset p σ) (K.productCoord p σ) 1 x
  contDiff_and_abs_le_const : ContDiff ℝ ∞ (fun z : ℝ × ℝ => K.productOffset z.1 z.2) ∧ ∀ p σ, K.baseData.deformationTime ≤ σ → |K.productOffset p σ| ≤ C
  exists_quasiChart : ∀ p (sg : ℝ → ℝ), ContDiff ℝ ∞ sg → (∀ t, sg t ∈ Icc 0 (K.baseData.deformationTime + 1)) → ∀ x₀ : RealFourSpace, (realFourSpaceToComplexPair x₀).2 ∈ K.gluing.cuspComplementBoundedLog →
    2 * K.gluing.depth ^ (1 / 20 : ℝ) ≤ BubblingData.height x₀ → K.shiftedHeight x₀ ≤ 51 / 100 * K.widthAt p x₀ →
    (2 * (K.constants.lengthOffset + CB) ≤ K.constants.lengthOffset + K.baseDepth x₀ ∨ (∀ t ∈ Icc (BubblingData.height x₀ / 2) (2 * BubblingData.height x₀), sg t = sg (BubblingData.height x₀)) →
      K.HasQuasiChart p sg x₀ C CB True) ∧
    ((∀ t ∈ Icc (BubblingData.height x₀ / 2) (2 * BubblingData.height x₀), sg t ≤ K.baseData.deformationTime) →
      (∀ t ∈ Icc (1 / 2 : ℝ) 2, ∀ j, 1 ≤ j → j ≤ 15 → |iteratedDeriv j (fun t => sg (BubblingData.height x₀ * t)) t| ≤ Ks) →
      K.HasQuasiChart p sg x₀ C CB False)
  volumeDensity_bound : ∀ p, ∀ σ ∈ Icc 0 (K.baseData.deformationTime + 1), ∀ x : RealFourSpace, (realFourSpaceToComplexPair x).2 ∈ K.gluing.cuspComplementBoundedLog → 2 * K.gluing.depth ^ (1 / 20 : ℝ) ≤ BubblingData.height x →
    K.shiftedHeight x ≤ 51 / 100 * K.widthAt p x → (K.frame p σ).volumeDensity x ≤
    C * (Real.exp ((K.baseData.baseData σ).logDensity (realFourSpaceToComplexPair x).2) * |(fderiv ℝ (K.baseData.baseData σ).coord (realFourSpaceToComplexPair x).2).det|) / BubblingData.height x ^ 2

def EventuallyCollarGeometry : Prop := ∀ᶠ c in constantChoiceFilter, ∀ᶠ κ in 𝓝[>] (0 : ℝ), ∀ CB Ks : ℝ, 1 ≤ CB → 1 ≤ Ks → ∃ C : ℝ, 1 ≤ C ∧
  ∀ᶠ L in atTop, ∀ (g : GluingData) (D : ℝ × ℝ → ℂ) (B : BaseDataFamily), g.params = c.parameters → g.depth = L → g.IsAdmissible → BaseGeometry c g D B CB →
    GeometricChartProperties ⟨c, g, B, κ⟩ D CB Ks C

end BubbleGluing
end MonopoleEquations
