import MonopoleEquations.CollarDepthCharts.GluedFrameData
import MonopoleEquations.QuotientGluingModel.ExtendedCoverCoordinates
import MonopoleEquations.QuasiCharts.TubeModelDefs
import MonopoleEquations.NeckMetricEstimates.AdmissibleMetricPathCutoff
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal ComplexConjugate Manifold
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations

def AdmissibleChartAt {Y : Type} (U : Set RealFourSpace) (pr : RealFourSpace → Y) (e : Frame) (f ρ τ ζ : RealFourSpace → ℝ) (nj : RealFourSpace → Prop) (u : RealFourSpace)
    (C R W ε : ℝ) : Prop :=
  ∃ (φ : RealFourSpace → RealFourSpace) (e' : Frame), φ 0 = u ∧ ContDiffOn ℝ ∞ φ (ball 0 1) ∧ MapsTo φ (ball 0 1) U ∧
    e'.IsSmoothOn (ball 0 1) ∧ (∀ x ∈ ball (0 : RealFourSpace) 1, IsOrientedOrthogonalNormalizingIf (frameChangeDerivative e' e φ x) (nj (φ x))) ∧
    FrameBoundedOn e' (ball 0 1) 12 C ∧ IteratedFDerivBoundedOn (f ∘ φ) (ball 0 1) 12 C ∧ IteratedFDerivBoundedOn (ρ ∘ φ) (ball 0 1) 12 C ∧
    ‖fderiv ℝ (ζ ∘ φ) 0‖ ≤ C ∧ ((∃ᶠ y in 𝓝 u, ζ y ≠ 0) → e'.IsApproxParallelComplexStructureAt (f ∘ φ) ε 0) ∧
    (-3 ≤ τ u → τ u ≤ R → ‖covariantDeriv e' (0 : Connection ℝ) (τ ∘ φ) 0‖ ≤ 1) ∧
    (-2 ≤ τ u → (∃ m : ℕ, MultiplicityLe (pr ∘ φ) (ball 0 1) m ∧ W * m ≤ 1) ∧
      ∀ x ∈ ball (0 : RealFourSpace) 1, |min (τ (φ x)) R - min (τ u) R| ≤ 1 / 2)

namespace BubbleGluing
def sixteenthRoot (L : ℝ) : ℝ := L ^ (1 / 16 : ℝ)
def modelFrameRegion (c : ConstantChoice) (g : GluingData) (x y : ℝ) : Set ComplexTwoSpace := {u ∈ g.middleDomain | IsShallow c (5 / 4 * g.depth) u ∧ c.depth .horizontalDeck u < x * sixteenthRoot g.depth ∧
  (c.depth .horizontalNeg u < x * sixteenthRoot g.depth ∨ y * g.depth < c.depth .verticalDeck u + c.depth .verticalInvDeck u)}
def expChart (x : RealFourSpace) : ComplexTwoSpace := (Complex.exp (realFourSpaceToComplexPair x).1, (realFourSpaceToComplexPair x).2)
def IsDeckRelated (g : GluingData) (x x' : RealFourSpace) : Prop := ∃ j k m : ℤ,
  realFourSpaceToComplexPair x' = ((realFourSpaceToComplexPair x).1 + m * (2 * π * Complex.I), (realFourSpaceToComplexPair x).2 + g.torusLattice j k)
def IsFoldRelated (g : GluingData) (x x' : RealFourSpace) : Prop := (realFourSpaceToComplexPair x').1 = -conj (realFourSpaceToComplexPair x).1 ∧ g.IsReflection (realFourSpaceToComplexPair x).2 (realFourSpaceToComplexPair x').2
def IsDeckOrFoldRelated (g : GluingData) (x x' : RealFourSpace) : Prop := IsDeckRelated g x x' ∨ ∃ x'', IsFoldRelated g x x'' ∧ IsDeckRelated g x'' x'

structure ExtendedCollar (g : GluingData) where
  collar : FixedCurveCollar g
  collarMap : ℝ × ℝ → ℂ
  heightFunction : ℝ → ℝ
  collar_collarMap_eq : ∀ θ n, |n| < 1 → collar.collarMap (θ, n) = collarMap (θ, TubeModelGeometry.invTubeRadius * n)
  collar_heightFunction_eq : ∀ h, |h| < 1 → collar.heightFunction h = heightFunction (TubeModelGeometry.invTubeRadius * h)
  isLocalDiffeomorphAt_collarMap : ∀ θ n, |n| < 11 → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ collarMap (θ, n)
  collarMap_add_two_pi : ∀ θ n, |n| < 11 → collarMap (θ + 2 * π, n) = collarMap (θ, n) + g.torusLattice (-1) 2
  eq_of_collarMap_eq_add_torusLattice : ∀ θ n θ' n' j k, |n| < 11 → |n'| < 11 → collarMap (θ', n') = collarMap (θ, n) + g.torusLattice j k →
    n' = n ∧ ∃ m : ℤ, θ' = θ + m * (2 * π)
  isReflection_collarMap_neg : ∀ θ n, |n| < 11 → g.IsReflection (collarMap (θ, n)) (collarMap (θ, -n))
  contDiffOn_heightFunction : ContDiffOn ℝ ∞ heightFunction (Ioo (-11) 11)
  deriv_heightFunction_pos : ∀ h, |h| < 11 → 0 < deriv heightFunction h
  heightFunction_neg : ∀ h, heightFunction (-h) = -heightFunction h

def ExtendedCollar.collarChart {g : GluingData} (X : ExtendedCollar g) (x : RealFourSpace) : RealFourSpace :=
  complexPairToRealFourSpace (X.heightFunction (x 2) + x 3 * Complex.I, X.collarMap (x 1, x 0))
def evenCoordsNorm (x : RealFourSpace) : ℝ := ‖TubeModelGeometry.evenCoordsToComplex x‖
def prongChartDomain : Set RealFourSpace := {x | |x 0| < 10 ∧ -(TubeModelGeometry.invTubeRadius / 2) < x 2 ∧ x 2 < 10}

structure CollarGeometry (c : ConstantChoice) (g : GluingData) (X : ExtendedCollar g) (C₀ C R η : ℝ) where
  chartDomain : Set RealFourSpace
  fundamentalDomain : Set RealFourSpace
  frame : ℝ → Frame
  potential : ℝ → RealFourSpace → ℝ
  levelFunction : ℝ → RealFourSpace → ℝ
  cutoff : ℝ → RealFourSpace → ℝ
  weight : ℝ → ℝ
  volumeBound : ℝ → ℝ
  modelChartLevel : ℝ → ℝ
  prongLevel : ℝ
  prongPotential : ℝ → ℝ
  prongLength : ℝ → ℝ
  prongEpsilon : ℝ → ℝ
  isOpen_chartDomain : IsOpen chartDomain
  fundamentalDomain_subset : fundamentalDomain ⊆ chartDomain
  exists_hasExtendedCoverCoords_depth_gt : ∀ x ∈ chartDomain, ∃ a, g.HasExtendedCoverCoords (expChart x) a ∧ sixteenthRoot g.depth < c.depth .horizontalNeg a.2 + c.depth .horizontalDeck a.2
  exists_hasExtendedCoverCoords_not_mem_modelFrameRegion : ∀ x ∈ prongChartDomain, ∃ a, g.HasExtendedCoverCoords (expChart (X.collarChart x)) a ∧ a.2 ∉ modelFrameRegion c g 2 (2 / 5)
  evenCoordsNorm_gt_of_isDeckOrFoldRelated : ∀ x ∈ chartDomain, ∀ y ∈ prongChartDomain, IsDeckOrFoldRelated g (X.collarChart y) x → 3 < evenCoordsNorm y
  contDiffOn_and_isInvertible : ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => frame z.1 z.2) (univ ×ˢ chartDomain) ∧ (∀ s, ∀ x ∈ chartDomain, (frame s x).IsInvertible) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => potential z.1 z.2) (univ ×ˢ chartDomain) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => levelFunction z.1 z.2) (univ ×ˢ chartDomain) ∧ (∀ s, ContDiffOn ℝ ∞ (cutoff s) chartDomain) ∧
    ContDiff ℝ ∞ modelChartLevel ∧ ContDiff ℝ ∞ prongPotential ∧ ContDiff ℝ ∞ prongLength ∧ ContDiff ℝ ∞ prongEpsilon
  parameter_bounds : ∀ s, 0 < prongLength s ∧ prongLength s ≤ 1 ∧ 0 < prongEpsilon s ∧ prongEpsilon s ≤ 1 ∧ |prongPotential s| ≤ C ∧ ∀ x ∈ chartDomain, 0 ≤ cutoff s x ∧ cutoff s x ≤ 1
  exists_carry_of_rel : ∀ x ∈ chartDomain, ∀ x' ∈ chartDomain, IsDeckOrFoldRelated g x x' → ∃ φ sg, φ x = x' ∧ (∀ᶠ y in 𝓝 x, IsDeckOrFoldRelated g y (φ y)) ∧
    ∀ s, CarriesFrameFunctionAt (frame s) (frame s) (potential s) (potential s) φ sg x ∧ levelFunction s x = levelFunction s x' ∧ cutoff s x = cutoff s x'
  exists_deepLocus_carry_of_mem : ∀ x ∈ chartDomain, ∀ a, g.HasExtendedCoverCoords (expChart x) a → a.2 ∈ modelFrameRegion c g 2 (2 / 5) → ∃ D, ∃ p ∈ c.deepLocus D, ∃ φ sg,
    tubeChart c.parameters D p = a.2 ∧ 3 * errorZoneDepth g.depth < tubeLogWeight c.initialDepth D p ∧ φ x = complexPairToRealFourSpace p ∧
    (∀ᶠ y in 𝓝 x, g.HasExtendedCoverCoords (expChart y) (a.1, tubeChart c.parameters D (realFourSpaceToComplexPair (φ y)))) ∧ ∀ s,
      CarriesFrameFunctionAt (frame s) (potentialFrame (c.tubeModelPotential (scaleParameter c g.depth) D ∘ realFourSpaceToComplexPair)) (potential s) (potentialLogVolume (c.tubeModelPotential (scaleParameter c g.depth) D ∘ realFourSpaceToComplexPair)) φ sg x ∧
      levelFunction s x = modelChartLevel s ∧ cutoff s x = 1
  mem_and_carry_of_three_lt_radius : ∀ y ∈ prongChartDomain, 3 < evenCoordsNorm y → X.collarChart y ∈ chartDomain ∧ ∃ sg, ∀ s,
    CarriesFrameFunctionAt (TubeModelGeometry.adaptedFrame (-1) (prongLength s) (prongEpsilon s)) (frame s) (fun _ => prongPotential s) (potential s) X.collarChart sg y ∧
      levelFunction s (X.collarChart y) = prongLevel ∧ cutoff s (X.collarChart y) = TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex y)
  mem_centres_or_exists_relAfterWalls : ∀ u ∈ g.middlePieceAwayFromCorners, u ∈ modelFrameRegion c g (3 / 2) (9 / 20) ∨ ∃ b a, g.RelAfterWalls a ((.middle, b), u) ∧
    ((∃ x ∈ fundamentalDomain, g.HasExtendedCoverCoords (expChart x) a) ∨ ∃ y ∈ prongChartDomain, 0 ≤ y 2 ∧ evenCoordsNorm y ≤ 6 ∧ g.HasExtendedCoverCoords (expChart (X.collarChart y)) a)
  weight_bounds : ∀ s ∈ Icc (0 : ℝ) 1, 0 < weight s ∧ weight s ≤ g.depth⁻¹ ∧ 0 ≤ volumeBound s ∧
    Real.exp (-(errorZoneDepth g.depth / 10)) + volumeBound s + C₀ * (prongLength s * prongEpsilon s) ≤ η * weight s ∧
    (-2 ≤ modelChartLevel s → weight s * (C₀ * g.depth ^ 2) ≤ 1) ∧ ∃ x ∈ chartDomain, 0 ≤ levelFunction s x
  startTime_zero_eq_and_le_neg_four : modelChartLevel 0 = prongLevel ∧ prongLevel ≤ -4
  cutoff_eq_one_of_neg_two_le : ∀ s, ∀ x ∈ chartDomain, -2 ≤ levelFunction s x → cutoff s x = 1
  chartConditions_of_le : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ fundamentalDomain, levelFunction s x ≤ R →
    AdmissibleChartAt chartDomain (Quot.mk (IsDeckOrFoldRelated g)) (frame s) (potential s) 1 (levelFunction s) (cutoff s) (fun _ => True) x C R (weight s) 0
  chartConditions_zero : ∀ R', ∀ x ∈ fundamentalDomain, AdmissibleChartAt chartDomain (Quot.mk (IsDeckOrFoldRelated g)) (frame 0) (potential 0) 1 (levelFunction 0) (cutoff 0) (fun _ => True) x C R' (weight 0) 0
  exists_measurable_volume_domains : ∀ s ∈ Icc (0 : ℝ) 1, ∃ D D' : Set RealFourSpace, MeasurableSet D ∧ MeasurableSet D' ∧ D ⊆ chartDomain ∧ D' ⊆ chartDomain ∧
    (∀ x ∈ fundamentalDomain, levelFunction s x ≤ R ∨ s = 0 → ∃ x' ∈ D, IsDeckOrFoldRelated g x x') ∧ (∀ x ∈ fundamentalDomain, cutoff s x ≠ 1 → ∃ x' ∈ D', IsDeckOrFoldRelated g x x') ∧
    ∫⁻ x in D, ENNReal.ofReal ((frame s).volumeDensity x) ≤ ENNReal.ofReal C ∧
    ∫⁻ x in D', ENNReal.ofReal ((frame s).volumeDensity x) ≤ ENNReal.ofReal (volumeBound s)

end BubbleGluing
end MonopoleEquations
