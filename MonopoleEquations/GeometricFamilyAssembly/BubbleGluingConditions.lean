import MonopoleEquations.GeometricFamilyAssembly.GluingAssemblyData
import MonopoleEquations.CollarDepthCharts.CollarEndChart
import MonopoleEquations.ThinTubeGluing.TubeCoveringCharts
import MonopoleEquations.QuasiCharts.AdaptedTubeCharts
open scoped ContDiff Topology RealInnerProductSpace Manifold ENNReal Real
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open FourManifoldQuotient
structure FrameCarryingLaws : Prop where
  carries_comp : ∀ {e e' e'' : Frame} {f f' f'' : RealFourSpace → ℝ} {φ φ' : RealFourSpace → RealFourSpace} {sg sg' : ℝ} {x : RealFourSpace},
    (∀ᶠ y in 𝓝 (φ x), (e' y).IsInvertible) → CarriesFrameFunctionAt e e' f f' φ sg x → CarriesFrameFunctionAt e' e'' f' f'' φ' sg' (φ x) →
    CarriesFrameFunctionAt e e'' f f'' (φ' ∘ φ) (sg * sg') x
  link_of_carries : ∀ {X : Type} [TopologicalSpace X] (Ω : Set X) {p p' : RealFourSpace → X} {e e' : ℝ → Frame} {f f' : ℝ → RealFourSpace → ℝ}
    {φ : RealFourSpace → RealFourSpace} {x : RealFourSpace}, (∀ s, ∃ sg, CarriesFrameFunctionAt (e s) (e' s) (f s) (f' s) φ sg x) → p' ∘ φ =ᶠ[𝓝 x] p →
    FrameRelatedGerms Ω p p' e e' x (φ x) ∧ ∀ s, f s x = f' s (φ x)
  linearCondition_of_imp : ∀ {O : RealFourSpace →L[ℝ] RealFourSpace} {p q : Prop}, IsOrientedOrthogonalNormalizingIf O p → (q → p) → IsOrientedOrthogonalNormalizingIf O q
  isApproxParallelComplexStructureAt_add_const_iff : ∀ (e : Frame) (f : RealFourSpace → ℝ) (k ε : ℝ) (x : RealFourSpace), e.IsApproxParallelComplexStructureAt (fun y => f y + k) ε x ↔ e.IsApproxParallelComplexStructureAt f ε x
  isApproxParallelComplexStructureAt_mono : ∀ (e : Frame) (f : RealFourSpace → ℝ) (ε ε' : ℝ) (x : RealFourSpace), ε ≤ ε' → e.IsApproxParallelComplexStructureAt f ε x → e.IsApproxParallelComplexStructureAt f ε' x
def VolumeLowerBoundOfMultiplicity : Prop := ∀ C m : ℝ, ∃ v > 0, ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
  [CompactSpace X] [IsManifold (𝓡 4) ∞ X] {ι : Type} (F : LocalFrameSystem X ι) (Ω : Set X) (s : ℝ) (ψ : RealFourSpace → X) (e : Frame)
  (n : ℕ), F.IsAdaptedLocalIsometry Ω s (ball 0 1) ψ e → FrameBoundedOn e (ball 0 1) 0 C → MultiplicityLe ψ (ball 0 1) n → (n : ℝ) ≤ m →
  F.TotalVolumeGe Ω s v

namespace BubbleGluing
def EventuallyModelFrameRegionProperties : Prop := ∀ᶠ c in constantChoiceFilter, ∀ᶠ L in atTop, ∀ g : GluingData, g.params = c.parameters → g.depth = L → g.IsAdmissible → ModelFrameRegionProperties c g
def EventuallyCellPotentialSmooth : Prop := ∀ᶠ c in constantChoiceFilter, ∀ᶠ L in atTop, ∀ g : GluingData, g.depth = L →
  ContDiffOn ℝ ∞ (cellPotential c g ∘ realFourSpaceToComplexPair) (realFourSpaceToComplexPair ⁻¹' g.endDomain)
def CompactGenericLocusInShallowRegion : Prop := ∀ᶠ c in constantChoiceFilter, genericLocus.Nonempty ∧ ∀ K ⊆ genericLocus, IsCompact K → ∀ᶠ L in atTop, ∀ g : GluingData, g.params = c.parameters →
  g.depth = L → g.IsAdmissible → K ⊆ g.middlePieceAwayFromCorners ∩ modelFrameRegion c g (3 / 2) (9 / 20)

def SameImageCriteria : Prop := ∀ (c : ConstantChoice) (C₁ C₀ C R η : ℝ) (𝔞 : AssemblyData c C₁ C₀ C R η), ModelFrameRegionProperties c (AssemblyData.gluingData 𝔞) →
  (∀ a : LabeledPiece × ComplexTwoSpace, a.2 ∈ 𝔞.gluingData.pieceDomain a.1 → (a.1.1 = .middle → a.2 ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5)) →
    𝔞.quotientModel.tubularInvolution.involution (𝔞.quotientModel.pieceMap a.1 a.2) ≠ 𝔞.quotientModel.pieceMap a.1 a.2 ∧ 𝔞.quotientFilling.quotientMap (𝔞.quotientModel.pieceMap a.1 a.2) = 𝔞.piecePoint a.1.1 a.2 ∧
    (∀ b : LabeledPiece × ComplexTwoSpace, 𝔞.gluingData.RelAfterSectors a b → b.1.1 = .middle → b.2 ∈ modelFrameRegion c 𝔞.gluingData 2 (2 / 5)) ∧
    {b : GluingPiece × ComplexTwoSpace | b.2 ∈ 𝔞.gluingData.pieceDomain (b.1, true) ∧ 𝔞.piecePoint b.1 b.2 = 𝔞.piecePoint a.1.1 a.2 ∧
      𝔞.quotientModel.tubularInvolution.involution (𝔞.quotientModel.pieceMap (b.1, true) b.2) ≠ 𝔞.quotientModel.pieceMap (b.1, true) b.2}.encard ≤ 16 ∧
    ∀ y : 𝔞.modelSpace, 𝔞.quotientModel.tubularInvolution.involution y ≠ y → 𝔞.quotientFilling.quotientMap y = 𝔞.piecePoint a.1.1 a.2 → ∃ b, y = 𝔞.quotientModel.pieceMap (a.1.1, b) a.2) ∧
  (∀ a b, 𝔞.gluingData.RelAfterSectors a b → 𝔞.gluingData.RelAfterSectors (swapLabel a.1, a.2) (swapLabel b.1, b.2)) ∧
  (∀ x, (x ∈ 𝔞.collarGeometry.chartDomain ∨ ∃ y ∈ prongChartDomain, TubeModelGeometry.evenCoordsToComplex y ≠ 0 ∧ x = 𝔞.extendedCollar.collarChart y) → expChart x ∈ 𝔞.gluingData.extendedCoverDomain ∧
    𝔞.quotientModel.tubularInvolution.involution (𝔞.quotientModel.extendedCoverMap (expChart x)) ≠ 𝔞.quotientModel.extendedCoverMap (expChart x) ∧ ∀ x', expChart x' ∈ 𝔞.gluingData.extendedCoverDomain →
      (IsDeckOrFoldRelated 𝔞.gluingData x x' → 𝔞.expChartPoint x = 𝔞.expChartPoint x') ∧
      (𝔞.quotientModel.tubularInvolution.involution (𝔞.quotientModel.extendedCoverMap (expChart x')) ≠ 𝔞.quotientModel.extendedCoverMap (expChart x') → 𝔞.expChartPoint x = 𝔞.expChartPoint x' → IsDeckOrFoldRelated 𝔞.gluingData x x')) ∧
  (∀ y ∈ prongChartDomain, ∀ y' ∈ prongChartDomain, IsDeckOrFoldRelated 𝔞.gluingData (𝔞.extendedCollar.collarChart y) (𝔞.extendedCollar.collarChart y') ↔ ∃ a b : ℤ,
    y' = TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) y ∨ y' = TubeModelGeometry.angleShift (a * (2 * π)) (b * (2 * π)) (TubeModelGeometry.negPlaneInvolution y)) ∧
  (∀ y, evenCoordsNorm y < TubeModelGeometry.invTubeRadius → 𝔞.quotientModel.tubularInvolution.tube (TubeModelGeometry.adaptedChartMap y) = 𝔞.quotientModel.extendedCoverMap (expChart (𝔞.extendedCollar.collarChart y))) ∧
  (∀ w, TubeModelGeometry.evenCoordsToComplex w ≠ 0 → ‖TubeModelGeometry.evenCoordsToComplex w‖ < 4 * TubeModelGeometry.invTubeRadius ^ 2 → ∀ y, fillingGluingMap simplyConnectedFillingMatrix (TubeModelGeometry.fillingChartMap (-1) w) = TubeModelGeometry.branchedCoverMap y →
    𝔞.chartMap .centralRegion w = 𝔞.chartMap .filling y ∧ 4 * evenCoordsNorm y ^ 2 = ‖TubeModelGeometry.evenCoordsToComplex w‖) ∧
  (∀ y, TubeModelGeometry.evenCoordsToComplex y ≠ 0 → ∃ w ∈ {w : RealFourSpace | w 1 ∈ Ico 0 (2 * π) ∧ w 3 ∈ Ico 0 (2 * π)},
    fillingGluingMap simplyConnectedFillingMatrix (TubeModelGeometry.fillingChartMap (-1) w) = TubeModelGeometry.branchedCoverMap y ∧ 4 * evenCoordsNorm y ^ 2 = ‖TubeModelGeometry.evenCoordsToComplex w‖) ∧ simplyConnectedFillingMatrix = TubeModelGeometry.gluingMatrix (-1)
def ChartFrameSystemExists : Prop := ∀ (c : ConstantChoice) (C₁ C₀ C R η : ℝ) (𝔞 : AssemblyData c C₁ C₀ C R η), ModelFrameRegionProperties c (AssemblyData.gluingData 𝔞) →
  (∃ F, 𝔞.IsChartFrameSystem F) ∧ (∀ i, 𝔞.chartCenters i ⊆ 𝔞.chartDomain i) ∧ (∀ p, ∃ i, ∃ u ∈ 𝔞.chartCenters i, 𝔞.chartMap i u = p) ∧
  IsOpen 𝔞.complementImageClosedBall ∧ (∀ u ∈ 𝔞.chartDomain .centralRegion, 𝔞.chartMap .centralRegion u ∉ 𝔞.complementImageClosedBall) ∧ (∀ p ∉ 𝔞.complementImageClosedBall, (∃ u ∈ 𝔞.chartDomain .centralRegion, 𝔞.chartMap .centralRegion u = p) ∨
    ∃ u ∈ 𝔞.chartDomain .filling, evenCoordsNorm u ≤ TubeModelGeometry.invTubeRadius / 2 ∧ 𝔞.chartMap .filling u = p) ∧
  ∀ i, ∀ u ∈ 𝔞.chartDomain i, i ≠ .centralRegion → (i = .filling → TubeModelGeometry.invTubeRadius / 2 < evenCoordsNorm u) → 𝔞.chartMap i u ∈ 𝔞.complementImageClosedBall
def LinkedWithEqualValuesIsEquivalence : Prop := ∀ (c : ConstantChoice) (C₁ C₀ C R η : ℝ) (𝔞 : AssemblyData c C₁ C₀ C R η), ModelFrameRegionProperties c (AssemblyData.gluingData 𝔞) →
  ∀ i, ∀ u ∈ 𝔞.chartDomain i, 𝔞.LinkedWithEqualValues i u i u ∧ ∀ j, ∀ v ∈ 𝔞.chartDomain j, 𝔞.LinkedWithEqualValues i u j v →
  𝔞.LinkedWithEqualValues j v i u ∧ ∀ k, ∀ w ∈ 𝔞.chartDomain k, 𝔞.LinkedWithEqualValues j v k w → 𝔞.LinkedWithEqualValues i u k w
def PieceChartsLinked : Prop := ∀ (c : ConstantChoice) (C₁ C₀ C R η : ℝ) (𝔞 : AssemblyData c C₁ C₀ C R η), ModelFrameRegionProperties c (AssemblyData.gluingData 𝔞) →
  ∀ i j, (i = .centralPiece ∨ i = .firstSidePiece ∨ i = .secondSidePiece) → (j = .centralPiece ∨ j = .firstSidePiece ∨ j = .secondSidePiece) → 𝔞.ChartsLinkedOnOverlap i j
def ExpChartLinked : Prop := ∀ (c : ConstantChoice) (C₁ C₀ C R η : ℝ) (𝔞 : AssemblyData c C₁ C₀ C R η), ModelFrameRegionProperties c (AssemblyData.gluingData 𝔞) →
  𝔞.ChartsLinkedOnOverlap .expChart .expChart ∧ 𝔞.ChartsLinkedOnOverlap .expChart .centralPiece ∧ 𝔞.ChartsLinkedOnOverlap .expChart .firstSidePiece ∧ 𝔞.ChartsLinkedOnOverlap .expChart .secondSidePiece
def FillingChartLinked : Prop := ∀ (c : ConstantChoice) (C₁ C₀ C R η : ℝ) (𝔞 : AssemblyData c C₁ C₀ C R η), ModelFrameRegionProperties c (AssemblyData.gluingData 𝔞) →
  𝔞.ChartsLinkedOnOverlap .filling .filling ∧ 𝔞.ChartsLinkedOnOverlap .filling .expChart ∧ 𝔞.ChartsLinkedOnOverlap .filling .centralPiece ∧ 𝔞.ChartsLinkedOnOverlap .filling .firstSidePiece ∧ 𝔞.ChartsLinkedOnOverlap .filling .secondSidePiece
def CentralRegionChartLinked : Prop := ∀ (c : ConstantChoice) (C₁ C₀ C R η : ℝ) (𝔞 : AssemblyData c C₁ C₀ C R η), ModelFrameRegionProperties c (AssemblyData.gluingData 𝔞) →
  ∀ j, 𝔞.ChartsLinkedOnOverlap .centralRegion j
def GluedFunctionsExist : Prop := ∀ (c : ConstantChoice) (C₁ C₀ C R η : ℝ) (𝔞 : AssemblyData c C₁ C₀ C R η), ModelFrameRegionProperties c (AssemblyData.gluingData 𝔞) →
  ContDiffOn ℝ ∞ (cellPotential c 𝔞.gluingData ∘ realFourSpaceToComplexPair) (realFourSpaceToComplexPair ⁻¹' 𝔞.gluingData.endDomain) → ∀ F, 𝔞.IsChartFrameSystem F → F.IsCompatible 𝔞.complementImageClosedBall ∧ ∃ f τ ζ ρ, 𝔞.IsGluedFunctions f τ ζ ρ

def CutoffQualitativeConditions : Prop := ∀ (c : ConstantChoice) (C₁ C₀ C R η : ℝ) (𝔞 : AssemblyData c C₁ C₀ C R η), ModelFrameRegionProperties c (AssemblyData.gluingData 𝔞) →
  ∀ F f τ ζ ρ, AssemblyData.IsChartFrameSystem 𝔞 F → LocalFrameSystem.IsCompatible F (AssemblyData.complementImageClosedBall 𝔞) → AssemblyData.IsGluedFunctions 𝔞 f τ ζ ρ →
  (∀ s, ∀ x ∈ 𝔞.collarGeometry.chartDomain, -2 ≤ 𝔞.collarGeometry.levelFunction s x → 𝔞.collarGeometry.cutoff s x = 1) →
  (∀ p, 0 ≤ ρ p ∧ ρ p ≤ 1) ∧ tsupport ρ ⊆ 𝔞.complementImageClosedBall ∧ ∀ s, (∀ p, -1 ≤ τ s p → ρ p = 1) ∧
    (∀ p, 0 ≤ ζ s p ∧ ζ s p ≤ 1) ∧ (∀ p ∈ tsupport (ζ s), ρ =ᶠ[𝓝 p] fun _ => 1) ∧ ∀ p, -2 ≤ τ s p → ζ s p = 1
def PieceChartBounds : Prop := ∀ (c : ConstantChoice) (C₁ C₀ C R η : ℝ) (𝔞 : AssemblyData c C₁ C₀ C R η), ModelFrameRegionProperties c (AssemblyData.gluingData 𝔞) →
  ∀ F f τ ζ ρ, AssemblyData.IsChartFrameSystem 𝔞 F → LocalFrameSystem.IsCompatible F (AssemblyData.complementImageClosedBall 𝔞) → AssemblyData.IsGluedFunctions 𝔞 f τ ζ ρ →
  1 ≤ C₁ → 1 ≤ c.lengthOffset → 1 ≤ 𝔞.gluingData.depth → 1600 * C₁ * c.lengthOffset ^ 6 ≤ C₀ → ∀ s ∈ Icc (0 : ℝ) 1, ∀ R',
  (∀ u ∈ 𝔞.chartCenters .centralPiece, HasBoundedChartAt F 𝔞.complementImageClosedBall s (f s) ρ (τ s) (ζ s) C₁ R' (𝔞.collarGeometry.weight s) (Real.exp (-(errorZoneDepth 𝔞.gluingData.depth / 10))) (𝔞.chartMap .centralPiece u) ∧
    ∃ (ψ : RealFourSpace → 𝔞.filledSpace) (e : Frame) (n : ℕ), F.IsAdaptedLocalIsometry 𝔞.complementImageClosedBall s (ball 0 1) ψ e ∧ FrameBoundedOn e (ball 0 1) 0 C₁ ∧
      MultiplicityLe ψ (ball 0 1) n ∧ (n : ℝ) ≤ 16 * (C₁ * ∏ D, (c.lengthOffset + c.depth D (realFourSpaceToComplexPair u)))) ∧
  ∀ i, i = .firstSidePiece ∨ i = .secondSidePiece → ∀ u ∈ 𝔞.chartCenters i, HasBoundedChartAt F 𝔞.complementImageClosedBall s (f s) ρ (τ s) (ζ s) C₁ R' (𝔞.collarGeometry.weight s) 0 (𝔞.chartMap i u)
def ExpChartBound : Prop := ∀ (c : ConstantChoice) (C₁ C₀ C R η : ℝ) (𝔞 : AssemblyData c C₁ C₀ C R η), ModelFrameRegionProperties c (AssemblyData.gluingData 𝔞) →
  ∀ F f τ ζ ρ, AssemblyData.IsChartFrameSystem 𝔞 F → LocalFrameSystem.IsCompatible F (AssemblyData.complementImageClosedBall 𝔞) → AssemblyData.IsGluedFunctions 𝔞 f τ ζ ρ →
  ∀ s R', ∀ x ∈ 𝔞.collarGeometry.chartDomain,
  AdmissibleChartAt 𝔞.collarGeometry.chartDomain (Quot.mk (IsDeckOrFoldRelated 𝔞.gluingData)) (𝔞.collarGeometry.frame s) (𝔞.collarGeometry.potential s) 1 (𝔞.collarGeometry.levelFunction s) (𝔞.collarGeometry.cutoff s) (fun _ => True) x C R' (𝔞.collarGeometry.weight s) 0 →
  HasBoundedChartAt F 𝔞.complementImageClosedBall s (f s) ρ (τ s) (ζ s) C R' (𝔞.collarGeometry.weight s) 0 (𝔞.chartMap .expChart x)
def FillingCentralChartBound : Prop := ∃ C₂ : ℝ, 1 ≤ C₂ ∧ ∀ (c : ConstantChoice) (C₁ C₀ C R η : ℝ) (𝔞 : AssemblyData c C₁ C₀ C R η),
  ModelFrameRegionProperties c (AssemblyData.gluingData 𝔞) →
  ∀ F f τ ζ ρ, AssemblyData.IsChartFrameSystem 𝔞 F → LocalFrameSystem.IsCompatible F (AssemblyData.complementImageClosedBall 𝔞) → AssemblyData.IsGluedFunctions 𝔞 f τ ζ ρ →
  ∀ s R' W, ∀ i, i = .filling ∨ i = .centralRegion → ∀ u ∈ 𝔞.chartCenters i,
  HasBoundedChartAt F 𝔞.complementImageClosedBall s (f s) ρ (τ s) (ζ s) (C₂ + |C|) R' W 0 (𝔞.chartMap i u)
def VolumeBounds : Prop := ∃ C₃ : ℝ, 1 ≤ C₃ ∧ ∀ (c : ConstantChoice) (C₁ C₀ C R η : ℝ) (𝔞 : AssemblyData c C₁ C₀ C R η),
  ModelFrameRegionProperties c (AssemblyData.gluingData 𝔞) →
  ∀ F f τ ζ ρ, AssemblyData.IsChartFrameSystem 𝔞 F → LocalFrameSystem.IsCompatible F (AssemblyData.complementImageClosedBall 𝔞) → AssemblyData.IsGluedFunctions 𝔞 f τ ζ ρ →
  0 ≤ C₁ → 0 ≤ C → ∀ s ∈ Icc (0 : ℝ) 1,
  F.VolumeLe 𝔞.complementImageClosedBall s {p | ζ s p ≠ 1} (𝔞.collarGeometry.volumeBound s + C₃ * (𝔞.collarGeometry.prongLength s * 𝔞.collarGeometry.prongEpsilon s)) ∧
  F.VolumeLe 𝔞.complementImageClosedBall s {p | τ s p ≤ R ∨ s = 0} (3 * C₁ + C + C₃)
def QuantitativeControlForAllTimes : Prop := ∃ C₄ : ℝ, 1 ≤ C₄ ∧ ∀ (c : ConstantChoice) (C₁ C₀ C R η : ℝ) (𝔞 : AssemblyData c C₁ C₀ C R η),
  ModelFrameRegionProperties c (AssemblyData.gluingData 𝔞) →
  ∀ F f τ ζ ρ, AssemblyData.IsChartFrameSystem 𝔞 F → LocalFrameSystem.IsCompatible F (AssemblyData.complementImageClosedBall 𝔞) → AssemblyData.IsGluedFunctions 𝔞 f τ ζ ρ →
  (∀ s, ∀ x ∈ 𝔞.collarGeometry.chartDomain, -2 ≤ 𝔞.collarGeometry.levelFunction s x → 𝔞.collarGeometry.cutoff s x = 1) →
  1 ≤ C₁ → 1 ≤ C → 1 ≤ c.lengthOffset → 1 ≤ 𝔞.gluingData.depth → 1600 * C₁ * c.lengthOffset ^ 6 + C₄ ≤ C₀ → ∀ C', 3 * C₁ + C + C₄ ≤ C' →
  ∀ s ∈ Icc (0 : ℝ) 1, ∃ v, 0 ≤ v ∧ Real.exp (-(errorZoneDepth 𝔞.gluingData.depth / 10)) + v ≤ η * 𝔞.collarGeometry.weight s ∧
    IsAdmissibleInCharts F 𝔞.complementImageClosedBall {p | τ s p ≤ R} s (f s) ρ (τ s) (ζ s) C' R (𝔞.collarGeometry.weight s) (Real.exp (-(errorZoneDepth 𝔞.gluingData.depth / 10))) v ∧
    (R < 𝔞.collarGeometry.modelChartLevel s → IsAdmissibleInCharts F 𝔞.complementImageClosedBall {p | τ s p ≤ R} s (f s) ρ (τ s) (ζ s) C' R (𝔞.collarGeometry.weight s) 0 v) ∧
    (s = 0 → ∀ R', IsAdmissibleInCharts F 𝔞.complementImageClosedBall univ s (f s) ρ (τ s) (ζ s) C' R' (𝔞.collarGeometry.weight s) (Real.exp (-(errorZoneDepth 𝔞.gluingData.depth / 10))) v)

def ExistsLoopThroughInterface : Prop := ∀ᶠ c in constantChoiceFilter, ∃ W K₀ : Set RealFourSpace, IsOpen W ∧ IsPreconnected W ∧ IsCompact K₀ ∧ K₀ ⊆ W ∧
  ∀ K : Set RealFourSpace, IsCompact K → K₀ ⊆ K → K ⊆ W → ∀ C₁ : ℝ, ∃ C₅ : ℝ, ∀ C' ≥ C₅, ∀ᶠ L in atTop, ∀ g : GluingData,
  g.params = c.parameters → g.depth = L → g.IsAdmissible → ∀ e f, GluedFrameData c g e f C₁ →
  ∀ (S : Type) [TopologicalSpace S] [ChartedSpace RealFourSpace S] [IsManifold (𝓡 4) ∞ S] (ι : Type) (F : LocalFrameSystem S ι)
    (Ω : Set S) (ζ : S → ℝ) (p : ComplexTwoSpace → S), F.IsCompatible Ω → F.IsAdaptedLocalIsometry Ω 0 (realFourSpaceToComplexPair ⁻¹' modelFrameRegion c g 2 (2 / 5)) (p ∘ realFourSpaceToComplexPair) e →
    (∀ u ∈ modelFrameRegion c g 2 (2 / 5), p u ∈ Ω ∧ ζ (p u) = 1 ∧ ∀ u' ∈ modelFrameRegion c g 2 (2 / 5),
      (p u = p u' ↔ ∃ b, g.RelAfterSectors ((.middle, true), u) ((.middle, b), u'))) →
    Nonempty (LocalOrientationReversingLoop F Ω 0 ζ K₀ K C' L⁻¹)
def HasThinTubeEndOfCollarEnd : Prop := ∀ (c : ConstantChoice) (C₁ C₀ C R η : ℝ) (𝔞 : AssemblyData c C₁ C₀ C R η), ModelFrameRegionProperties c (AssemblyData.gluingData 𝔞) →
  ∀ F f τ ζ ρ, AssemblyData.IsChartFrameSystem 𝔞 F → LocalFrameSystem.IsCompatible F (AssemblyData.complementImageClosedBall 𝔞) → AssemblyData.IsGluedFunctions 𝔞 f τ ζ ρ →
  ∀ θ (_ : CollarEndChart 𝔞.collarGeometry (θ / 20)), 0 < θ → 10 ≤ R →
  ∀ [MeasurableSpace 𝔞.filledSpace] [BorelSpace 𝔞.filledSpace] (𝒜 : FiniteAtlas 𝔞.filledSpace) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜) (S : ℝ → ConformalStructureData B) (C' v : ℝ),
  RealizesFrameSystem F 𝔞.complementImageClosedBall B (fun s => (S s).metric) → (S 1).conformalFactor = f 1 → (S 1).cutoff = ρ → (S 1).depth = τ 1 →
  (S 1).QuantitativeControl 𝔞.complementImageClosedBall {p | (S 1).depth p ≤ R} (ζ 1) C' R (𝔞.collarGeometry.weight 1) 0 v → 𝔞.collarGeometry.weight 1 ≤ 1 →
  HasThinTubeEnd 𝔞.filledSpace 𝒜 B (S 1) 𝔞.complementImageClosedBall C' R θ
def ThinTubeGeometricFamilyExists : Prop := GeometricFamilyExists HasThinTubeEnd

end BubbleGluing
end MonopoleEquations
