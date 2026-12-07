import MonopoleEquations.CollarDepthCharts.BubbleGluingConstructions
import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
import MonopoleEquations.NeckMetricEstimates.OrientationReversingLoop
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations

def IsQuasiChart {κ : Type} (U : Set RealFourSpace) (e : Frame) (f : RealFourSpace → ℝ) (Λ : κ → RealFourSpace → ℝ) (nj : Prop) (u : RealFourSpace)
    (C ε m : ℝ) : Prop :=
  ∃ (φ : RealFourSpace → RealFourSpace) (e' : Frame), φ 0 = u ∧ ContDiffOn ℝ ∞ φ (ball 0 1) ∧ MapsTo φ (ball 0 1) U ∧
    e'.IsSmoothOn (ball 0 1) ∧ (∀ x ∈ ball (0 : RealFourSpace) 1, IsOrientedOrthogonalNormalizingIf (frameChangeDerivative e' e φ x) nj) ∧
    FrameBoundedOn e' (ball 0 1) 12 C ∧ IteratedFDerivBoundedOn (f ∘ φ) (ball 0 1) 12 C ∧ e'.IsApproxParallelComplexStructureAt (f ∘ φ) ε 0 ∧
    (∃ n : ℕ, MultiplicityLe φ (ball 0 1) n ∧ (n : ℝ) ≤ m) ∧
    ∀ a, ContDiffOn ℝ ∞ (Λ a ∘ φ) (ball 0 1) ∧ IteratedFDerivBoundedOn (fun x => Λ a (φ x) - Λ a u) (ball 0 1) 12 C ∧
      ∀ x ∈ ball (0 : RealFourSpace) 1, ‖fderiv ℝ (Λ a ∘ φ) x‖ ≤ 1 / 10

def CarriesFrameFunctionAt (e e' : Frame) (f f' : RealFourSpace → ℝ) (φ : RealFourSpace → RealFourSpace) (sg : ℝ) (x : RealFourSpace) : Prop :=
  IsSmoothNear φ x ∧ ∀ᶠ y in 𝓝 x, IsOrientedOrthogonalNormalizingIf (frameChangeDerivative e e' φ y) True ∧ complexStructureSign (frameChangeDerivative e e' φ y) = sg ∧ f y = f' (φ y)

def potentialLogVolume (u : RealFourSpace → ℝ) (x : RealFourSpace) : ℝ := Real.log ((potentialFrame u).volumeDensity x) - u x

namespace BubbleGluing
def scaleParameter (c : ConstantChoice) (L : ℝ) : ℝ := (2 * L + 2 * c.lengthOffset)⁻¹
def errorZoneDepth (L : ℝ) : ℝ := L ^ (1 / 24 : ℝ)
def cellDepths (g : GluingData) (κ : ComplexTwoSpace) : Fin 3 → ℝ :=
  ![2 * g.depth / 3 - logNorm κ.2, 2 * g.depth / 3 - 2 * logNorm κ.1 + logNorm κ.2, 2 * g.depth / 3 + 2 * logNorm κ.1]
def cellPotential (c : ConstantChoice) (g : GluingData) (κ : ComplexTwoSpace) : ℝ := -2 * logNorm κ.1 - 2 * logNorm κ.2 +
  selfInteractionTerm c.lengthOffset (scaleParameter c g.depth) (cellDepths g κ 0) + selfInteractionTerm c.lengthOffset (scaleParameter c g.depth) (cellDepths g κ 1) + farInteractionTerm c.lengthOffset (scaleParameter c g.depth) (cellDepths g κ 0 + cellDepths g κ 1)
def boolSign (b : Bool) : ℝ := if b then -1 else 1
def logDepth (c : ConstantChoice) (D : TubeFace) (x : RealFourSpace) : ℝ := Real.log (c.lengthOffset + c.depth D (realFourSpaceToComplexPair x))

def IsShallow (c : ConstantChoice) (S : ℝ) (u : ComplexTwoSpace) : Prop := c.depth .horizontalNeg u ≤ S ∧ c.depth .horizontalDeck u ≤ S

structure GluedFrameData (c : ConstantChoice) (g : GluingData) (e : Frame) (f : RealFourSpace → ℝ) (C : ℝ) : Prop where
  smoothOn_potentialDomain : e.IsSmoothOn (realFourSpaceToComplexPair ⁻¹' c.potentialDomain (scaleParameter c g.depth)) ∧ ContDiffOn ℝ ∞ f (realFourSpaceToComplexPair ⁻¹' c.potentialDomain (scaleParameter c g.depth))
  mem_potentialDomain_of_isShallow : ∀ u ∈ g.middleDomain, IsShallow c (3 / 2 * g.depth) u → u ∈ c.potentialDomain (scaleParameter c g.depth)
  eq_potentialFrame_of_depth_lt : ∀ u ∈ c.potentialDomain (scaleParameter c g.depth), (∀ D, c.depth D u < 2 * errorZoneDepth g.depth) →
    complexSecondDeriv (c.potential (scaleParameter c g.depth) ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) ∈ posDefComplexLinearOperators ∧ e (complexPairToRealFourSpace u) = potentialFrame (c.potential (scaleParameter c g.depth) ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u) ∧
    f (complexPairToRealFourSpace u) = potentialLogVolume (c.potential (scaleParameter c g.depth) ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace u)
  carries_tubeModel_of_deep : ∀ D, ∀ p ∈ c.deepLocus D, tubeChart c.parameters D p ∈ c.potentialDomain (scaleParameter c g.depth) →
    (3 * errorZoneDepth g.depth < tubeLogWeight c.initialDepth D p ∨ (c.terminalDepth + 1 < tubeLogWeight c.initialDepth D p ∧ AnalyticAt ℂ (tubeChart c.parameters D) p)) →
    complexSecondDeriv (c.tubeModelPotential (scaleParameter c g.depth) D ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace p) ∈ posDefComplexLinearOperators ∧
    CarriesFrameFunctionAt (potentialFrame (c.tubeModelPotential (scaleParameter c g.depth) D ∘ realFourSpaceToComplexPair)) e (potentialLogVolume (c.tubeModelPotential (scaleParameter c g.depth) D ∘ realFourSpaceToComplexPair)) f
      (realMapOfComplexPairMap (tubeChart c.parameters D)) 1 (complexPairToRealFourSpace p)
  exists_carry_across_gluing_boundary : ∀ a b : LabeledPiece × ComplexTwoSpace, g.PairGluingSymm a b ∨ g.TubeGluing .verticalDeck .verticalDeck true (fun p p' => p' = verticalFoldingMap p) a b ∨
      g.TubeGluing .verticalInv .verticalInv true (fun p p' => p' = verticalFoldingMap p) a b →
    IsShallow c (3 / 2 * g.depth) a.2 → IsShallow c (3 / 2 * g.depth) b.2 → ∃ Φ : ComplexTwoSpace → ComplexTwoSpace, Φ a.2 = b.2 ∧
      (∀ᶠ u in 𝓝 a.2, g.RelAfterFolds (a.1, u) (b.1, Φ u)) ∧ CarriesFrameFunctionAt e e f f (realMapOfComplexPairMap Φ) (boolSign (xor a.1.2 b.1.2)) (complexPairToRealFourSpace a.2)
  exists_carry_fold_cusp : ∀ p ∈ g.tubeStrip .horizontalNeg 1, c.terminalDepth + 2 ≤ |logNorm p.2| → ∃ Φ : ComplexTwoSpace → ComplexTwoSpace,
    (∀ᶠ p' in 𝓝 p, Φ (g.normalizedTubeChart .horizontalNeg p') = g.normalizedTubeChart .horizontalNeg (horizontalNegFoldingMap p')) ∧
      CarriesFrameFunctionAt e e f f (realMapOfComplexPairMap Φ) (-1) (complexPairToRealFourSpace (g.normalizedTubeChart .horizontalNeg p))
  cellPotential_compatible : (potentialFrame (cellPotential c g ∘ realFourSpaceToComplexPair)).IsSmoothOn (realFourSpaceToComplexPair ⁻¹' g.endDomain) ∧ (∀ κ ∈ g.endDomain, complexSecondDeriv (cellPotential c g ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace κ) ∈ posDefComplexLinearOperators) ∧
    ∀ a b, g.SectorGluing a b → ∃ Φ : ComplexTwoSpace → ComplexTwoSpace, Φ a.2 = b.2 ∧ (∀ᶠ u in 𝓝 a.2, g.SectorGluing (a.1, u) (b.1, Φ u)) ∧
      CarriesFrameFunctionAt e (potentialFrame (cellPotential c g ∘ realFourSpaceToComplexPair)) f (potentialLogVolume (cellPotential c g ∘ realFourSpaceToComplexPair)) (realMapOfComplexPairMap Φ) (boolSign (xor a.1.2 b.1.2)) (complexPairToRealFourSpace a.2)
  isQuasiChart_of_isShallow : ∀ u ∈ g.middlePieceAwayFromCorners, IsShallow c (5 / 4 * g.depth) u → IsQuasiChart (realFourSpaceToComplexPair ⁻¹' (g.middleDomain ∩ c.potentialDomain (scaleParameter c g.depth))) e f (logDepth c) True (complexPairToRealFourSpace u) C
    (Real.exp (-(errorZoneDepth g.depth / 10))) (C * ∏ D, (c.lengthOffset + c.depth D u))
  isQuasiChart_cell : ∀ κ : ComplexTwoSpace, κ.1 ≠ 0 → κ.2 ≠ 0 → g.scaledLogNormRadius κ ≤ 35 → IsQuasiChart (realFourSpaceToComplexPair ⁻¹' g.endDomain) (potentialFrame (cellPotential c g ∘ realFourSpaceToComplexPair)) (potentialLogVolume (cellPotential c g ∘ realFourSpaceToComplexPair))
    (fun _ : Empty => 0) True (complexPairToRealFourSpace κ) C 0 (C * g.depth ^ 2)
  volume_le : ∫⁻ x in realFourSpaceToComplexPair ⁻¹' c.potentialDomain (scaleParameter c g.depth), ENNReal.ofReal (e.volumeDensity x) ≤ ENNReal.ofReal C ∧
    ∫⁻ x in realFourSpaceToComplexPair ⁻¹' g.endDomain, ENNReal.ofReal ((potentialFrame (cellPotential c g ∘ realFourSpaceToComplexPair)).volumeDensity x) ≤ ENNReal.ofReal C

def ExistsGluedFrame : Prop := ∀ᶠ c in constantChoiceFilter, ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ L in atTop, ∀ g : GluingData, g.params = c.parameters → g.depth = L →
  g.IsAdmissible ∧ ∃ e f, GluedFrameData c g e f C

end BubbleGluing
end MonopoleEquations
