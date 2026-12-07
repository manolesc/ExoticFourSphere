import MonopoleEquations.ControlledCharts.ControlledChartEstimates
import MonopoleEquations.CollarDepthCharts.GluedFrameData
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing

def GluedFrameSmoothOnPotentialDomain : Prop := ∀ᶠ c : ConstantChoice in constantChoiceFilter, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L : ℝ in atTop,
  (c.gluedFrame L).IsSmoothOn (realFourSpaceToComplexPair ⁻¹' c.potentialDomain (scaleParameter c L)) ∧ ContDiffOn ℝ ∞ (c.gluedLogVolume L) (realFourSpaceToComplexPair ⁻¹' c.potentialDomain (scaleParameter c L)) ∧
  ∀ u ∈ c.potentialDomain (scaleParameter c L), complexSecondDeriv (c.potentialOnRealFourSpace L) (complexPairToRealFourSpace u) ∈ posDefComplexLinearOperators ∧ c.gluedMetricOperator L (complexPairToRealFourSpace u) ∈ posDefComplexLinearOperators ∧ (c.gluedStructureMap L (complexPairToRealFourSpace u)).IsInvertible ∧
    (c.gluedFrame L).volumeDensity (complexPairToRealFourSpace u) ≤ C * Real.exp (c.potential (scaleParameter c L) u) ∧
    ((∀ D, c.depth D u < 2 * errorZoneDepth L) → c.gluedFrame L (complexPairToRealFourSpace u) = potentialFrame (c.potentialOnRealFourSpace L) (complexPairToRealFourSpace u) ∧
      c.gluedLogVolume L (complexPairToRealFourSpace u) = potentialLogVolume (c.potentialOnRealFourSpace L) (complexPairToRealFourSpace u))
def DeepTubeCarriesModelFrame : Prop := ∀ᶠ c : ConstantChoice in constantChoiceFilter, ∀ᶠ L : ℝ in atTop, ∀ D, ∀ p ∈ c.deepLocus D, tubeChart c.parameters D p ∈ c.potentialDomain (scaleParameter c L) →
  (3 * errorZoneDepth L < tubeLogWeight c.initialDepth D p ∨
    (c.terminalDepth + 1 < tubeLogWeight c.initialDepth D p ∧ AnalyticAt ℂ (tubeChart c.parameters D) p)) →
  complexSecondDeriv (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace p) ∈ posDefComplexLinearOperators ∧ CarriesFrameFunctionAt (potentialFrame (c.tubeModelPotentialOnRealFourSpace L D)) (c.gluedFrame L) (potentialLogVolume (c.tubeModelPotentialOnRealFourSpace L D)) (c.gluedLogVolume L)
    (realMapOfComplexPairMap (tubeChart c.parameters D)) 1 (complexPairToRealFourSpace p)
def NormalizedPointDepthEstimate : Prop := ∀ᶠ c : ConstantChoice in constantChoiceFilter, ∃ C : ℝ, ∀ᶠ L : ℝ in atTop, ∀ g : GluingData, g.params = c.parameters → g.depth = L → g.IsAdmissible ∧
  ∀ D, ∀ p ∈ g.normalizedTubeDomain D, g.scaledLogNorm p.1 < 50 → g.normalizedTubeChart D p ∈ g.middleDomain → D ≠ .horizontalDeck → g.fromNormalized D p ∈ c.deepLocus D ∧
    L / 100 ≤ tubeLogWeight c.initialDepth D (g.fromNormalized D p) ∧
    |2 * tubeLogWeight c.initialDepth D (g.fromNormalized D p) + c.triangularEndDepthSum D (g.fromNormalized D p).2 - 2 * L + 2 * faceMultiplicity D * logNorm p.1 -
      if D = .horizontalNeg then 2 * c.neighbourDepth D 2 (g.fromNormalized D p).2 else 0| ≤ C
def MiddleDomainDepthStable : Prop := ∀ᶠ c : ConstantChoice in constantChoiceFilter, ∀ᶠ L : ℝ in atTop, ∀ g : GluingData, g.params = c.parameters → g.depth = L →
  g.IsAdmissible ∧ (∀ u ∈ g.middleDomain, IsShallow c (3 / 2 * g.depth) u → u ∈ c.potentialDomain (scaleParameter c g.depth)) ∧
  ∀ u ∈ g.middlePieceAwayFromCorners, IsShallow c (5 / 4 * g.depth) u → ∀ u' ∈ genericLocus,
    (∀ D, |Real.log (c.lengthOffset + c.depth D u') - Real.log (c.lengthOffset + c.depth D u)| ≤ 1 / 10 ^ 5) →
    u' ∈ g.middleDomain ∧ u' ∈ c.potentialDomain (scaleParameter c g.depth)
def TubeModelPotentialsAgreeAcross (c : ConstantChoice) (g : GluingData) (D D' : TubeFace) (W : ComplexTwoSpace → ComplexTwoSpace) (σ : ℝ) : Prop :=
  ∀ p ∈ c.deepLocus D, W p ∈ c.deepLocus D' → tubeChart c.parameters D p ∈ c.potentialDomain (scaleParameter c g.depth) → tubeChart c.parameters D' (W p) ∈ c.potentialDomain (scaleParameter c g.depth) →
    IsHolomorphicWithSignAt W σ p ∧ c.tubeModelPotential (scaleParameter c g.depth) D =ᶠ[𝓝 p] volumeFormPullback (c.tubeModelPotential (scaleParameter c g.depth) D') W
def GluingTubeModelPotentialsAgree : Prop := ∀ᶠ c : ConstantChoice in constantChoiceFilter, ∀ᶠ L : ℝ in atTop, ∀ g : GluingData, g.params = c.parameters → g.depth = L →
  TubeModelPotentialsAgreeAcross c g .horizontal .horizontalNegDeck g.normalizedHorizontalGluingMap (-1) ∧ TubeModelPotentialsAgreeAcross c g .horizontalNegDeck .horizontal g.normalizedHorizontalGluingMap (-1) ∧
  TubeModelPotentialsAgreeAcross c g .verticalInvDeck .vertical g.normalizedVerticalGluingMap 1 ∧ TubeModelPotentialsAgreeAcross c g .verticalDeck .verticalDeck g.normalizedVerticalFoldingMap (-1) ∧ TubeModelPotentialsAgreeAcross c g .verticalInv .verticalInv g.normalizedVerticalFoldingMap (-1)
def GluedFrameCarriedAcrossWalls : Prop := ∀ᶠ c : ConstantChoice in constantChoiceFilter, ∀ᶠ L : ℝ in atTop, ∀ g : GluingData, g.params = c.parameters → g.depth = L →
  ∀ a b : LabeledPiece × ComplexTwoSpace, g.PairGluingSymm a b ∨ g.TubeGluing .verticalDeck .verticalDeck true (fun p p' => p' = verticalFoldingMap p) a b ∨
      g.TubeGluing .verticalInv .verticalInv true (fun p p' => p' = verticalFoldingMap p) a b →
    IsShallow c (3 / 2 * g.depth) a.2 → IsShallow c (3 / 2 * g.depth) b.2 → ∃ Φ : ComplexTwoSpace → ComplexTwoSpace, Φ a.2 = b.2 ∧
      (∀ᶠ u in 𝓝 a.2, g.RelAfterFolds (a.1, u) (b.1, Φ u)) ∧
      CarriesFrameFunctionAt (c.gluedFrame g.depth) (c.gluedFrame g.depth) (c.gluedLogVolume g.depth) (c.gluedLogVolume g.depth) (realMapOfComplexPairMap Φ) (boolSign (xor a.1.2 b.1.2)) (complexPairToRealFourSpace a.2)
def GluedFrameCarriedByFold : Prop := ∀ᶠ c : ConstantChoice in constantChoiceFilter, ∀ᶠ L : ℝ in atTop, ∀ g : GluingData, g.params = c.parameters → g.depth = L →
  ∀ p ∈ g.tubeStrip .horizontalNeg 1, c.terminalDepth + 2 ≤ |logNorm p.2| → ∃ Φ : ComplexTwoSpace → ComplexTwoSpace,
    (∀ᶠ p' in 𝓝 p, Φ (g.normalizedTubeChart .horizontalNeg p') = g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap p')) ∧
      CarriesFrameFunctionAt (c.gluedFrame g.depth) (c.gluedFrame g.depth) (c.gluedLogVolume g.depth) (c.gluedLogVolume g.depth) (realMapOfComplexPairMap Φ) (-1) (complexPairToRealFourSpace (g.normalizedTubeChart .horizontalNeg p))
def CellPotentialRegularity : Prop := ∀ᶠ c : ConstantChoice in constantChoiceFilter, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ g : GluingData, g.params = c.parameters → g.depth = L →
  (potentialFrame (cellPotential c g ∘ realFourSpaceToComplexPair)).IsSmoothOn (realFourSpaceToComplexPair ⁻¹' g.endDomain) ∧
  (∀ κ ∈ g.endDomain, IsSmoothNear (cellPotential c g) κ ∧ complexSecondDeriv (cellPotential c g ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace κ) ∈ posDefComplexLinearOperators) ∧
  (∀ κ : ComplexTwoSpace, κ.1 ≠ 0 → κ.2 ≠ 0 → g.scaledLogNormRadius κ ≤ 35 → IsQuasiChart (realFourSpaceToComplexPair ⁻¹' g.endDomain) (potentialFrame (cellPotential c g ∘ realFourSpaceToComplexPair)) (potentialLogVolume (cellPotential c g ∘ realFourSpaceToComplexPair))
    (fun _ : Empty => 0) True (complexPairToRealFourSpace κ) C 0 (C * g.depth ^ 2)) ∧
  ∫⁻ x in realFourSpaceToComplexPair ⁻¹' g.endDomain, ENNReal.ofReal ((potentialFrame (cellPotential c g ∘ realFourSpaceToComplexPair)).volumeDensity x) ≤ ENNReal.ofReal C
def CellFrameCarriedBySectorGluing : Prop := ∀ᶠ c : ConstantChoice in constantChoiceFilter, ∀ᶠ L : ℝ in atTop, ∀ g : GluingData, g.params = c.parameters → g.depth = L →
  ∀ a b, g.SectorGluing a b → ∃ Φ : ComplexTwoSpace → ComplexTwoSpace, Φ a.2 = b.2 ∧
  (∀ᶠ u in 𝓝 a.2, g.SectorGluing (a.1, u) (b.1, Φ u)) ∧
  CarriesFrameFunctionAt (c.gluedFrame g.depth) (potentialFrame (cellPotential c g ∘ realFourSpaceToComplexPair)) (c.gluedLogVolume g.depth) (potentialLogVolume (cellPotential c g ∘ realFourSpaceToComplexPair)) (realMapOfComplexPairMap Φ)
    (boolSign (xor a.1.2 b.1.2)) (complexPairToRealFourSpace a.2)
def MiddlePieceQuasiCharts : Prop := ∀ᶠ c : ConstantChoice in constantChoiceFilter, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ g : GluingData, g.params = c.parameters → g.depth = L →
  ∀ u ∈ g.middlePieceAwayFromCorners, IsShallow c (5 / 4 * g.depth) u → IsQuasiChart (realFourSpaceToComplexPair ⁻¹' (g.middleDomain ∩ c.potentialDomain (scaleParameter c g.depth))) (c.gluedFrame g.depth) (c.gluedLogVolume g.depth) (logDepth c) True
    (complexPairToRealFourSpace u) C (Real.exp (-(errorZoneDepth g.depth / 10))) (C * ∏ D, (c.lengthOffset + c.depth D u))
def PotentialLeInitialAddConst : Prop := ∀ᶠ c : ConstantChoice in constantChoiceFilter, ∃ C : ℝ, ∀ t : ℝ, 0 ≤ t → (∀ u ∈ c.potentialDomain t, c.potential t u ≤ c.potential 0 u + C)
def FiniteBaseVolume : Prop := ∀ᶠ c : ConstantChoice in constantChoiceFilter, ∀ D, ∫⁻ w : ℂ, ENNReal.ofReal (Real.exp (c.basePotential 0 D w)) < ⊤
def FiniteInitialVolume : Prop := ∀ᶠ c : ConstantChoice in constantChoiceFilter, ∫⁻ u in genericLocus, ENNReal.ofReal (Real.exp (c.potential 0 u)) < ⊤
end MonopoleEquations.BubbleGluing
