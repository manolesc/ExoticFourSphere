import MonopoleEquations.QuasiCharts.TubeModelDefs
import MonopoleEquations.ThinTubeGluing.TubeCoveringCharts
open scoped ContDiff Topology Real RealInnerProductSpace ENNReal Manifold
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace TubeModelGeometry

def modelCoordinateInv (w : ℂ) : ℂ := Function.invFunOn modelCoordinate {0}ᶜ w

def evenPlaneRotation (α : ℝ) : RealFourSpace →L[ℝ] RealFourSpace := piLpCLM ![Real.cos α • piLpProj ℝ 0 - Real.sin α • piLpProj ℝ 2, piLpProj ℝ 1,
  Real.sin α • piLpProj ℝ 0 + Real.cos α • piLpProj ℝ 2, piLpProj ℝ 3]

def slitSector (β : ℝ) : Set RealFourSpace := {x | evenCoordsToComplex x * Complex.exp (-β * Complex.I) ∈ Complex.slitPlane}

def argBranch (β : ℝ) (x : RealFourSpace) : ℝ := β + Complex.arg (evenCoordsToComplex x * Complex.exp (-β * Complex.I))

def threeHalvesPowBranch (β : ℝ) (x : RealFourSpace) : ℂ :=
  Complex.exp (3 / 2 * β * Complex.I) * PlanarFieldEquations.threeHalvesPow (evenCoordsToComplex x * Complex.exp (-β * Complex.I))

def adaptedChartLift (k : ℤ) (l ε β : ℝ) (x : RealFourSpace) : RealFourSpace := WithLp.toLp 2 ![(modelCoordinateInv (threeHalvesPowBranch β x)).re,
  x 1 / l + k * argBranch β x - 2 * k / 3 * cutoffArgSubStep (modelCoordinateInv (threeHalvesPowBranch β x)), (modelCoordinateInv (threeHalvesPowBranch β x)).im, x 3 / ε]

def coverToFillingChart (l ε : ℝ) (x : RealFourSpace) : RealFourSpace := WithLp.toLp 2 ![x 0, x 1 / l, x 2, x 3 / ε]

def puncturedTubeDomain (Rm : ℝ) : Set RealFourSpace := {x | evenCoordsToComplex x ≠ 0 ∧ ‖evenCoordsToComplex x‖ < Rm}

def halfPuncturedTubeDomain (Rm : ℝ) : Set RealFourSpace := {x | evenCoordsToComplex x ≠ 0 ∧ ‖evenCoordsToComplex x‖ < Rm ∧ -(invTubeRadius / 2) < x 2}

def IsDeckLattice (k : ℤ) (l ε : ℝ) (L : DeckPeriodicTubeSolutions.DeckLattice) : Prop := L.screwShift = -(2 * π * k * l / 3) ∧ L.translationPeriod = 2 * π * ε

def ModelDataCompatibility : Prop := evenCoordsToComplex = PlanarFieldEquations.planeComplexCoord ∧ cubeRootOfUnity = PlanarFieldEquations.cubeRootOfUnity ∧ (PlanarFieldEquations.warpedMetric 0).logConformalFactor = logConformalFactor ∧ (PlanarFieldEquations.warpedMetric 0).firstFiberWarp = coshReWeight ∧ (PlanarFieldEquations.warpedMetric 0).secondFiberWarp = coshImWeight ∧
  (PlanarFieldEquations.warpedMetric 0).orthonormalFrame = scaledModelFrame 1 1 ∧ (∀ w, w ≠ 0 → modelCoordinateInv (modelCoordinate w) = w ∧ modelCoordinate (modelCoordinateInv w) = w ∧ modelCoordinateInv w ≠ 0 ∧ IsSmoothNear modelCoordinateInv w ∧
    modelCoordinateInv (-w) = -modelCoordinateInv w ∧ (1 / 4 ≤ ‖w‖ → modelCoordinateInv w = w) ∧ (‖w‖ < 1 / 4 → ‖modelCoordinateInv w‖ < 1 / 4)) ∧
  (∀ k l ε, (k = 1 ∨ k = -1) → 0 < l → 0 < ε → ∃ L, IsDeckLattice k l ε L ∧ L.area = 4 * π ^ 2 * l * ε / 3 ∧
    L.mesh ≤ 2 * π * max l ε) ∧
  ∀ α, IsOrientedOrthogonalNormalizingIf (evenPlaneRotation α) False ∧ evenPlaneRotation α ∘L evenPlaneRotation (-α) = 1 ∧ IsOrientedOrthogonalNormalizingIf (evenPlaneRotation π) True ∧
    leftRightMulCLM (PlanarFieldEquations.quaternionExpJ (-α / 2)) (PlanarFieldEquations.quaternionExpJ (α / 2)) = evenPlaneRotation (-α)

def SectorLiftProperties : Prop := ∀ (k : ℤ) (l ε : ℝ), k = 1 ∨ k = -1 → 0 < l → 0 < ε →
  (∀ β, IsOpen (slitSector β) ∧ ∀ x ∈ slitSector β, IsSmoothNear (adaptedChartLift k l ε β) x ∧ adaptedChartLift k l ε β x ∈ adaptedDomain ∧
    ‖modelCoordinate (evenCoordsToComplex (adaptedChartLift k l ε β x))‖ = DeckPeriodicTubeSolutions.threeHalvesRadius x ∧
    frameChange PlanarFieldEquations.branchedCoverMetric.orthonormalFrame (adaptedFrame k l ε) (adaptedChartLift k l ε β) x = evenPlaneRotation (argBranch β x / 2) ∧
    NormalizesComplexStructure (frameChange PlanarFieldEquations.branchedCoverMetric.orthonormalFrame (adaptedFrame k l ε) (adaptedChartLift k l ε β) x ∘L
      leftRightMulCLM (DeckPeriodicTubeSolutions.spinFrameChange (evenCoordsToComplex x)).1 (DeckPeriodicTubeSolutions.spinFrameChange (evenCoordsToComplex x)).2.1)) ∧
  (∀ x, evenCoordsToComplex x ≠ 0 → x ∈ slitSector (Complex.arg (evenCoordsToComplex x)) ∧
    ∀ β β', branchedCoverMap (adaptedChartLift k l ε β x) = branchedCoverMap (adaptedChartLift k l ε β' x)) ∧
  (∀ L, IsDeckLattice k l ε L → ∀ x x', evenCoordsToComplex x ≠ 0 → evenCoordsToComplex x' ≠ 0 →
    (branchedCoverMap (adaptedChartLift k l ε 0 x) = branchedCoverMap (adaptedChartLift k l ε 0 x') ↔ ∃ a b : ℤ, x' = L.deckTransform a b x)) ∧
  (∀ w ∈ adaptedDomain, ∃ x, evenCoordsToComplex x ≠ 0 ∧ branchedCoverMap (adaptedChartLift k l ε 0 x) = branchedCoverMap w ∧ DeckPeriodicTubeSolutions.threeHalvesRadius x = ‖modelCoordinate (evenCoordsToComplex w)‖) ∧
  (∀ x, evenCoordsToComplex x ≠ 0 → ‖evenCoordsToComplex x‖ < 1 / 16 → fillingGluingMap (gluingMatrix k) (fillingChartMap k (coverToFillingChart l ε x)) = branchedCoverMap (adaptedChartLift k l ε 0 x)) ∧
  (∀ x, IsSmoothNear (coverToFillingChart l ε) x ∧ (‖evenCoordsToComplex x‖ < 1 / 16 → frameChange PlanarFieldEquations.branchedCoverMetric.orthonormalFrame (fillingFrame l ε) (coverToFillingChart l ε) x = 1)) ∧
  ∀ L, IsDeckLattice k l ε L → ∀ (a b : ℤ) x, coverToFillingChart l ε (L.deckTransform a b x) = fillingDeckTransformation k a b (coverToFillingChart l ε x)

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {ι : Type}

structure AdaptedTubeCharts (F : LocalFrameSystem X ι) (Ω : Set X) (s : ℝ) (k : ℤ) (l ε Rm : ℝ) (πA πC : RealFourSpace → X) : Prop where
  adapted_isAdaptedLocalIsometry : F.IsAdaptedLocalIsometry Ω s (puncturedTubeDomain Rm) πA (adaptedFrame k l ε)
  filling_isAdaptedLocalIsometry : F.IsAdaptedLocalIsometry Ω s fillingDomain πC (fillingFrame l ε)
  adapted_eq_iff : ∀ x ∈ puncturedTubeDomain Rm, ∀ x' ∈ puncturedTubeDomain Rm, πA x = πA x' ↔ branchedCoverMap x = branchedCoverMap x'
  filling_eq_iff : ∀ y ∈ fillingDomain, ∀ y' ∈ fillingDomain, πC y = πC y' ↔ fillingChartMap k y = fillingChartMap k y'
  filling_eq_adapted_iff : ∀ y ∈ fillingDomain, ∀ x ∈ puncturedTubeDomain Rm, πC y = πA x ↔ evenCoordsToComplex y ≠ 0 ∧ fillingGluingMap (gluingMatrix k) (fillingChartMap k y) = branchedCoverMap x
  adapted_mem_of_one_lt_norm : ∀ x ∈ puncturedTubeDomain Rm, 1 < ‖evenCoordsToComplex x‖ → πA x ∈ Ω

structure HalfAdaptedTubeCharts (F : LocalFrameSystem X ι) (Ω : Set X) (s : ℝ) (k : ℤ) (l ε Rm : ℝ) (πH πC : RealFourSpace → X) : Prop where
  adapted_isAdaptedLocalIsometry : F.IsAdaptedLocalIsometry Ω s (halfPuncturedTubeDomain Rm) πH (adaptedFrame k l ε)
  filling_isAdaptedLocalIsometry : F.IsAdaptedLocalIsometry Ω s fillingDomain πC (fillingFrame l ε)
  adapted_eq_iff : ∀ x ∈ halfPuncturedTubeDomain Rm, ∀ x' ∈ halfPuncturedTubeDomain Rm, πH x = πH x' ↔ branchedCoverMap x = branchedCoverMap x'
  filling_eq_iff : ∀ y ∈ fillingDomain, ∀ y' ∈ fillingDomain, πC y = πC y' ↔ fillingChartMap k y = fillingChartMap k y'
  filling_eq_adapted_iff : ∀ y ∈ fillingDomain, ∀ x ∈ halfPuncturedTubeDomain Rm, πC y = πH x ↔ evenCoordsToComplex y ≠ 0 ∧ fillingGluingMap (gluingMatrix k) (fillingChartMap k y) = branchedCoverMap x
  adapted_mem_of_one_lt_norm : ∀ x ∈ halfPuncturedTubeDomain Rm, 1 < ‖evenCoordsToComplex x‖ → πH x ∈ Ω

def extendByInvolution (πH : RealFourSpace → X) (x : RealFourSpace) : X := if 0 ≤ x 2 then πH x else πH (negPlaneInvolution x)

def tubeCoveringMap (k : ℤ) (l ε : ℝ) (πA πC : RealFourSpace → X) (x : RealFourSpace) : X :=
  open Classical in if x ∈ fillingDomain then πC (coverToFillingChart l ε x) else πA (adaptedChartLift k l ε 0 x)
end

def TubeCoveringProperties : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
    {ι : Type} (F : LocalFrameSystem X ι) (Ω : Set X) (s : ℝ) (k : ℤ) (l ε Rm : ℝ) (πA πC : RealFourSpace → X) (L : DeckPeriodicTubeSolutions.DeckLattice),
    k = 1 ∨ k = -1 → 0 < l → 0 < ε → 1 ≤ Rm → IsDeckLattice k l ε L → AdaptedTubeCharts F Ω s k l ε Rm πA πC →
  F.IsAdaptedLocalIsometry ∅ s (DeckPeriodicTubeSolutions.tube Rm) (tubeCoveringMap k l ε πA πC) PlanarFieldEquations.branchedCoverMetric.orthonormalFrame ∧
  (∀ x ∈ DeckPeriodicTubeSolutions.tube Rm, ∀ y ∈ DeckPeriodicTubeSolutions.tube Rm,
    tubeCoveringMap k l ε πA πC x = tubeCoveringMap k l ε πA πC y ↔ ∃ a b : ℤ, y = L.deckTransform a b x) ∧
  (∀ β, ∀ x ∈ DeckPeriodicTubeSolutions.tube Rm ∩ slitSector β, adaptedChartLift k l ε β x ∈ puncturedTubeDomain Rm ∧
    tubeCoveringMap k l ε πA πC =ᶠ[𝓝 x] πA ∘ adaptedChartLift k l ε β ∧
    (1 / 4 ≤ DeckPeriodicTubeSolutions.threeHalvesRadius x → ‖evenCoordsToComplex (adaptedChartLift k l ε β x)‖ = DeckPeriodicTubeSolutions.threeHalvesRadius x) ∧
    (DeckPeriodicTubeSolutions.threeHalvesRadius x < 1 / 4 → ‖evenCoordsToComplex (adaptedChartLift k l ε β x)‖ < 1 / 4)) ∧
  (∀ x, evenCoordsToComplex x = 0 → tubeCoveringMap k l ε πA πC x ∈ πC '' fillingDomain) ∧
  ∀ ρ, 1 / 4 ≤ ρ → ρ ≤ Rm → tubeCoveringMap k l ε πA πC '' DeckPeriodicTubeSolutions.tube ρ = πC '' fillingDomain ∪ πA '' puncturedTubeDomain ρ

def HalfTubeChartsExtend : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
    {ι : Type} (F : LocalFrameSystem X ι) (Ω : Set X) (s : ℝ) (k : ℤ) (l ε Rm : ℝ) (πH πC : RealFourSpace → X),
    0 < l → 0 < ε → HalfAdaptedTubeCharts F Ω s k l ε Rm πH πC → AdaptedTubeCharts F Ω s k l ε Rm (extendByInvolution πH) πC ∧
    ∀ ρ, ρ ≤ Rm → extendByInvolution πH '' puncturedTubeDomain ρ = πH '' halfPuncturedTubeDomain ρ

def ExistsTubeCoveringChart : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] {ι : Type} (F : LocalFrameSystem X ι) (Ω : Set X) {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
    (M : ℝ → CompatibleMetric B) (s : ℝ) (k : ℤ) (l ε Rm : ℝ) (πA πC : RealFourSpace → X) (L : DeckPeriodicTubeSolutions.DeckLattice),
    RealizesFrameSystem F Ω B M → s ∈ Icc (0 : ℝ) 1 → k = 1 ∨ k = -1 → 0 < l → 0 < ε → 1 ≤ Rm → IsDeckLattice k l ε L →
    AdaptedTubeCharts F Ω s k l ε Rm πA πC → ∃ T : TubeCoveringChart (M s) Ω L Rm, T.coveringMap = tubeCoveringMap k l ε πA πC

def ExistsTubeChartOfHalfTube : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] {ι : Type} (F : LocalFrameSystem X ι) (Ω : Set X) {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
    (M : ℝ → CompatibleMetric B) (s : ℝ) (k : ℤ) (l ε Rm : ℝ) (πH πC : RealFourSpace → X),
    RealizesFrameSystem F Ω B M → s ∈ Icc (0 : ℝ) 1 → k = 1 ∨ k = -1 → 0 < l → 0 < ε → 1 ≤ Rm →
    HalfAdaptedTubeCharts F Ω s k l ε Rm πH πC → ∀ ρ, 1 ≤ ρ → ρ ≤ Rm →
  ∃ (L : DeckPeriodicTubeSolutions.DeckLattice) (T : TubeCoveringChart (M s) Ω L ρ), L.area = 4 * π ^ 2 * l * ε / 3 ∧ L.mesh ≤ 2 * π * max l ε ∧
    T.coveringMap '' DeckPeriodicTubeSolutions.tube ρ = πC '' fillingDomain ∪ πH '' halfPuncturedTubeDomain ρ ∧ ∀ x ∈ DeckPeriodicTubeSolutions.tube ρ,
      (DeckPeriodicTubeSolutions.threeHalvesRadius x < 1 / 4 ∧ T.coveringMap x ∈ πC '' fillingDomain) ∨ ∃ y ∈ halfPuncturedTubeDomain ρ, 0 ≤ y 2 ∧ T.coveringMap x = πH y ∧
        (1 / 4 ≤ DeckPeriodicTubeSolutions.threeHalvesRadius x → ‖evenCoordsToComplex y‖ = DeckPeriodicTubeSolutions.threeHalvesRadius x) ∧ (DeckPeriodicTubeSolutions.threeHalvesRadius x < 1 / 4 → ‖evenCoordsToComplex y‖ < 1 / 4)

end TubeModelGeometry
end MonopoleEquations
