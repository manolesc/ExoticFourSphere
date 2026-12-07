import MonopoleEquations.CollarDepthCharts.CollarGeometryDefinitions
import MonopoleEquations.QuotientGluingModel.FibrePushAndNeckRegions
import MonopoleEquations.QuotientGluingModel.GluingClassesFiniteness
import MonopoleEquations.APrioriEstimates.GeometryAndDegreeReduction
open scoped ContDiff Topology RealInnerProductSpace Manifold ENNReal Real
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
namespace BubbleGluing
inductive ChartKind | centralPiece | firstSidePiece | secondSidePiece | expChart | filling | centralRegion

structure AssemblyData (c : ConstantChoice) (C₁ C₀ C R η : ℝ) where
  gluingData : GluingData
  gluingData_params_eq : gluingData.params = c.parameters
  isAdmissible : gluingData.IsAdmissible
  extendedCollar : ExtendedCollar gluingData
  frame : Frame
  scalarFunction : RealFourSpace → ℝ
  gluedFrameData : GluedFrameData c gluingData frame scalarFunction C₁
  collarGeometry : CollarGeometry c gluingData extendedCollar C₀ C R η
  modelSpace : Type
  [instTopologicalSpaceModelSpace : TopologicalSpace modelSpace]
  [instChartedSpaceModelSpace : ChartedSpace RealFourSpace modelSpace]
  [closedFourManifold_modelSpace : ClosedFourManifold modelSpace]
  quotientModel : QuotientModel gluingData extendedCollar.collar modelSpace
  filledSpace : Type
  [instTopologicalSpaceFilledSpace : TopologicalSpace filledSpace]
  [instChartedSpaceFilledSpace : ChartedSpace RealFourSpace filledSpace]
  [closedFourManifold_filledSpace : ClosedFourManifold filledSpace]
  quotientFilling : QuotientFilling quotientModel.tubularInvolution simplyConnectedFillingMatrix filledSpace
attribute [instance] AssemblyData.instTopologicalSpaceModelSpace AssemblyData.instChartedSpaceModelSpace AssemblyData.closedFourManifold_modelSpace AssemblyData.instTopologicalSpaceFilledSpace AssemblyData.instChartedSpaceFilledSpace AssemblyData.closedFourManifold_filledSpace

namespace AssemblyData
variable {c : ConstantChoice} {C₁ C₀ C R η : ℝ} (𝔞 : AssemblyData c C₁ C₀ C R η)
def piecePoint (i : GluingPiece) (u : ComplexTwoSpace) : 𝔞.filledSpace := 𝔞.quotientFilling.quotientMap (𝔞.quotientModel.pieceMap (i, true) u)
def expChartPoint (x : RealFourSpace) : 𝔞.filledSpace := 𝔞.quotientFilling.quotientMap (𝔞.quotientModel.extendedCoverMap (expChart x))
def chartDomain : ChartKind → Set RealFourSpace
  | .centralPiece => realFourSpaceToComplexPair ⁻¹' modelFrameRegion c 𝔞.gluingData 2 (2 / 5)
  | .firstSidePiece | .secondSidePiece => realFourSpaceToComplexPair ⁻¹' 𝔞.gluingData.endDomain
  | .expChart => 𝔞.collarGeometry.chartDomain
  | .filling => {y ∈ prongChartDomain | TubeModelGeometry.evenCoordsToComplex y ≠ 0}
  | .centralRegion => TubeModelGeometry.fillingDomain
def chartMap : ChartKind → RealFourSpace → 𝔞.filledSpace
  | .centralPiece => 𝔞.piecePoint .middle ∘ realFourSpaceToComplexPair
  | .firstSidePiece => 𝔞.piecePoint .firstEnd ∘ realFourSpaceToComplexPair
  | .secondSidePiece => 𝔞.piecePoint .secondEnd ∘ realFourSpaceToComplexPair
  | .expChart => 𝔞.expChartPoint
  | .filling => 𝔞.expChartPoint ∘ 𝔞.extendedCollar.collarChart
  | .centralRegion => 𝔞.quotientFilling.solidTorusMap ∘ TubeModelGeometry.fillingChartMap (-1)
def chartFrame : ChartKind → ℝ → Frame
  | .centralPiece, _ => 𝔞.frame
  | .firstSidePiece, _ | .secondSidePiece, _ => potentialFrame (cellPotential c 𝔞.gluingData ∘ realFourSpaceToComplexPair)
  | .expChart, s => 𝔞.collarGeometry.frame s
  | .filling, s => TubeModelGeometry.adaptedFrame (-1) (𝔞.collarGeometry.prongLength s) (𝔞.collarGeometry.prongEpsilon s)
  | .centralRegion, s => TubeModelGeometry.fillingFrame (𝔞.collarGeometry.prongLength s) (𝔞.collarGeometry.prongEpsilon s)
def chartPotential (s : ℝ) : ChartKind → RealFourSpace → ℝ
  | .centralPiece => 𝔞.scalarFunction
  | .firstSidePiece | .secondSidePiece => potentialLogVolume (cellPotential c 𝔞.gluingData ∘ realFourSpaceToComplexPair)
  | .expChart => 𝔞.collarGeometry.potential s
  | .filling | .centralRegion => fun _ => 𝔞.collarGeometry.prongPotential s
def chartLevel (s : ℝ) : ChartKind → RealFourSpace → ℝ
  | .centralPiece | .firstSidePiece | .secondSidePiece => fun _ => 𝔞.collarGeometry.modelChartLevel s
  | .expChart => 𝔞.collarGeometry.levelFunction s
  | .filling | .centralRegion => fun _ => 𝔞.collarGeometry.prongLevel
def chartCutoff (s : ℝ) : ChartKind → RealFourSpace → ℝ
  | .centralPiece | .firstSidePiece | .secondSidePiece => 1
  | .expChart => 𝔞.collarGeometry.cutoff s
  | .filling => fun y => TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex y)
  | .centralRegion => 0
def chartWeight : ChartKind → RealFourSpace → ℝ
  | .centralPiece | .firstSidePiece | .secondSidePiece | .expChart => 1
  | .filling => fun y => TubeModelGeometry.innerCutoff (TubeModelGeometry.evenCoordsToComplex y)
  | .centralRegion => 0
def complementImageClosedBall : Set 𝔞.filledSpace := (𝔞.quotientFilling.solidTorusMap '' (univ ×ˢ closedBall 0 (1 / 4)))ᶜ
def LinkedWithEqualValues (i : ChartKind) (u : RealFourSpace) (j : ChartKind) (v : RealFourSpace) : Prop :=
  FrameRelatedGerms 𝔞.complementImageClosedBall (𝔞.chartMap i) (𝔞.chartMap j) (𝔞.chartFrame i) (𝔞.chartFrame j) u v ∧ chartWeight i u = chartWeight j v ∧
    ∀ s, 𝔞.chartPotential s i u = 𝔞.chartPotential s j v ∧ 𝔞.chartLevel s i u = 𝔞.chartLevel s j v ∧ 𝔞.chartCutoff s i u = 𝔞.chartCutoff s j v
def ChartsLinkedOnOverlap (i j : ChartKind) : Prop := ∀ u ∈ 𝔞.chartDomain i, ∀ v ∈ 𝔞.chartDomain j, 𝔞.chartMap i u = 𝔞.chartMap j v → 𝔞.LinkedWithEqualValues i u j v
def IsChartFrameSystem (F : LocalFrameSystem 𝔞.filledSpace ChartKind) : Prop := F.domain = 𝔞.chartDomain ∧ LocalFrameSystem.«parametrization» F = 𝔞.chartMap ∧ F.frame = 𝔞.chartFrame
structure IsGluedFunctions (f τ ζ : ℝ → 𝔞.filledSpace → ℝ) (ρ : 𝔞.filledSpace → ℝ) : Prop where
  comp_chartMap_eq : ∀ i, ∀ u ∈ 𝔞.chartDomain i, ρ (𝔞.chartMap i u) = chartWeight i u ∧
    ∀ s, f s (𝔞.chartMap i u) = 𝔞.chartPotential s i u ∧ τ s (𝔞.chartMap i u) = 𝔞.chartLevel s i u ∧ ζ s (𝔞.chartMap i u) = 𝔞.chartCutoff s i u
  contMDiff_potential : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × 𝔞.filledSpace => f z.1 z.2
  contMDiff_level : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ fun z : ℝ × 𝔞.filledSpace => τ z.1 z.2
  contMDiff_cutoff : ∀ s, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ζ s)
  contMDiff_weight : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ρ
def chartCenters : ChartKind → Set RealFourSpace
  | .centralPiece => realFourSpaceToComplexPair ⁻¹' (𝔞.gluingData.middlePieceAwayFromCorners ∩ modelFrameRegion c 𝔞.gluingData (3 / 2) (9 / 20))
  | .firstSidePiece | .secondSidePiece => {x | (realFourSpaceToComplexPair x).1 ≠ 0 ∧ (realFourSpaceToComplexPair x).2 ≠ 0 ∧ 𝔞.gluingData.scaledLogNormRadius (realFourSpaceToComplexPair x) ≤ 35}
  | .expChart => 𝔞.collarGeometry.fundamentalDomain
  | .filling => {y | y ∈ TubeModelGeometry.adaptedFundamentalDomain 6 ∧ 0 ≤ y 2 ∧ 7 / 20 * TubeModelGeometry.invTubeRadius ≤ evenCoordsNorm y}
  | .centralRegion => {y | y ∈ TubeModelGeometry.fillingFundamentalDomain ∧ ‖TubeModelGeometry.evenCoordsToComplex y‖ < TubeModelGeometry.invTubeRadius ^ 2 / 2}
end AssemblyData

structure ModelFrameRegionProperties (c : ConstantChoice) (g : GluingData) : Prop where
  isOpen : IsOpen (modelFrameRegion c g 2 (2 / 5))
  centerRegion_subset : modelFrameRegion c g (3 / 2) (9 / 20) ⊆ modelFrameRegion c g 2 (2 / 5)
  mem_of_pairGluing_or_foldGluing : ∀ a b : LabeledPiece × ComplexTwoSpace, g.PairGluingSymm a b ∨ g.FoldGluing a b → a.2 ∈ modelFrameRegion c g 2 (2 / 5) → b.2 ∈ modelFrameRegion c g 2 (2 / 5)
  mem_of_cellGluing : ∀ a b, g.SectorGluing a b → a.2 ∈ modelFrameRegion c g 2 (2 / 5)
  not_mem_of_faceSelfGluing : ∀ a b, g.TubeGluing .horizontalDeck .horizontalDeck true g.HorizontalDeckFoldRel a b → a.2 ∉ modelFrameRegion c g 2 (2 / 5)
  mem_strip_and_le_abs_log_of_mem : ∀ p ∈ g.normalizedTubeDomain .horizontalNeg, g.scaledLogNorm p.1 < 1 → g.normalizedTubeChart .horizontalNeg p ∈ modelFrameRegion c g 2 (2 / 5) →
    p ∈ g.tubeStrip .horizontalNeg 1 ∧ c.terminalDepth + 2 ≤ |logNorm p.2|
  mem_of_log_depth_close : ∀ u ∈ modelFrameRegion c g (3 / 2) (9 / 20), ∀ u' ∈ g.middleDomain,
    (∀ D, |Real.log (c.lengthOffset + c.depth D u') - Real.log (c.lengthOffset + c.depth D u)| ≤ 1 / 10) → u' ∈ modelFrameRegion c g 2 (2 / 5)
  prod_depth_le : ∀ u ∈ g.middleDomain, ∏ D, (c.lengthOffset + c.depth D u) ≤ 100 * c.lengthOffset ^ 6 * g.depth ^ 2

def HasBoundedChartAt {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {ι : Type} (F : LocalFrameSystem X ι) (Ω : Set X) (s : ℝ)
    (f ρ τ ζ : X → ℝ) (C R W ε : ℝ) (p : X) : Prop :=
  ∃ (ψ : RealFourSpace → X) (e : Frame), F.IsAdaptedLocalIsometry Ω s (ball 0 1) ψ e ∧ ψ 0 = p ∧
    FrameBoundedOn e (ball 0 1) 12 C ∧ IteratedFDerivBoundedOn (f ∘ ψ) (ball 0 1) 12 C ∧ IteratedFDerivBoundedOn (ρ ∘ ψ) (ball 0 1) 12 C ∧
    ‖fderiv ℝ (ζ ∘ ψ) 0‖ ≤ C ∧ (p ∈ tsupport ζ → e.IsApproxParallelComplexStructureAt (f ∘ ψ) ε 0) ∧
    (-3 ≤ τ p → τ p ≤ R → ‖covariantDeriv e (0 : Connection ℝ) (τ ∘ ψ) 0‖ ≤ 1) ∧
    (-2 ≤ τ p → (∃ m : ℕ, MultiplicityLe ψ (ball 0 1) m ∧ W * m ≤ 1) ∧
      ∀ x ∈ ball (0 : RealFourSpace) 1, |min (τ (ψ x)) R - min (τ p) R| ≤ 1 / 2)

end BubbleGluing
end MonopoleEquations
