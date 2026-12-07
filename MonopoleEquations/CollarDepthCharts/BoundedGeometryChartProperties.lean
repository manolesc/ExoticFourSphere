import MonopoleEquations.CollarDepthCharts.BubblingData
open scoped ContDiff Topology Real ComplexConjugate Manifold ENNReal
open Set Metric Filter FourManifoldQuotient MeasureTheory
noncomputable section
namespace MonopoleEquations.BubbleGluing

def IsBoundedGeometryChart (K : BubblingData) (p : ℝ) (sg : ℝ → ℝ) (x₀ : RealFourSpace) (C CB : ℝ) (kv : Prop) (φ : RealFourSpace → RealFourSpace) (e' : Frame) : Prop :=
  φ 0 = x₀ ∧ ContDiffOn ℝ ∞ φ (ball 0 1) ∧ MapsTo φ (ball 0 1) (K.gluingRegion p) ∧
    e'.IsSmoothOn (ball 0 1) ∧ (∀ x ∈ ball (0 : RealFourSpace) 1, IsOrientedOrthogonalNormalizingIf (frameChangeDerivative e' (K.frameOfSchedule p sg) φ x) True) ∧
    FrameBoundedOn e' (ball 0 1) 12 C ∧ IteratedFDerivBoundedOn (K.logVolumeRatioOfSchedule p sg ∘ φ) (ball 0 1) 12 C ∧
    (kv → (∀ᶠ y in 𝓝 x₀, K.interpolationWeight p y = 1) → e'.IsApproxParallelComplexStructureAt (K.logVolumeRatioOfSchedule p sg ∘ φ) 0 0) ∧
    (∃ (n : ℕ) (m : ℝ), MultiplicityLe (Quot.mk K.DeckRelated ∘ φ) (ball 0 1) n ∧ (n : ℝ) ≤ (1 + BubblingData.height x₀) * m ∧
      K.BaseMultiplicityBound CB (sg (BubblingData.height x₀)) (realFourSpaceToComplexPair x₀).2 m) ∧
    (∀ a, ContDiffOn ℝ ∞ (K.logScales p a ∘ φ) (ball 0 1) ∧
      IteratedFDerivBoundedOn (fun x => K.logScales p a (φ x) - K.logScales p a x₀) (ball 0 1) 12 C ∧
      ∀ x ∈ ball (0 : RealFourSpace) 1, ‖fderiv ℝ (K.logScales p a ∘ φ) x‖ ≤ 1 / 10 ^ 6) ∧
    ∀ σ, K.baseData.deformationTime ≤ σ → (∀ t ∈ Icc (BubblingData.height x₀ / 2) (2 * BubblingData.height x₀), sg t = σ) → ∀ x ∈ ball (0 : RealFourSpace) 1, ∀ j k,
      |((K.baseData.baseData σ).coord ((realFourSpaceToComplexPair (φ x)).2 + K.gluing.torusLattice j k)).re| < π / K.baseData.periodScale σ - K.baseData.stripMargin →
        IsSmoothNear (K.stripCoord σ j k ∘ φ) x ∧ ‖fderiv ℝ (K.stripCoord σ j k ∘ φ) x‖ ≤ 1 / 10 ^ 6
theorem hasQuasiChart_iff_exists_isBoundedGeometryChart (K : BubblingData) (p sg x₀ C CB kv) : K.HasQuasiChart p sg x₀ C CB kv ↔ ∃ φ e', IsBoundedGeometryChart K p sg x₀ C CB kv φ e' := Iff.rfl

structure CutoffFunctionProperties : Prop where
  contDiff_ramp : ContDiff ℝ ∞ ramp
  ramp_values : ∀ t, (t ≤ 0 → ramp t = 0) ∧ (1 ≤ t → ramp t = t - 1 / 2) ∧ deriv ramp t = smoothStep t ∧ 0 ≤ ramp t ∧
    t - 1 / 2 ≤ ramp t ∧ ramp t ≤ max t 0
  cap_properties : ∀ R, ContDiff ℝ ∞ (softCap R) ∧ Monotone (softCap R) ∧ ∀ q, (q ≤ R + 6 → softCap R q = q) ∧
    (R + 7 ≤ q → softCap R q = R + 13 / 2) ∧ softCap R q ≤ q ∧ softCap R q ≤ R + 13 / 2 ∧ (0 ≤ R → 0 ≤ q → 0 ≤ softCap R q) ∧
    0 ≤ deriv (softCap R) q ∧ deriv (softCap R) q ≤ 1
  timeProfile_properties : ∀ a : DeformationData, 1 ≤ a.constant → 0 ≤ a.capRadius → ContDiff ℝ ∞ a.timeOfRadius ∧ Monotone a.timeOfRadius ∧ a.timeOfRadius a.radiusOffset = 0 ∧ a.timeOfRadius (a.radiusOffset + 2) ≤ 2 ∧
    ∀ r, |deriv a.timeOfRadius r| ≤ a.constant⁻¹ ∧ -9 / 2 ≤ a.timeOfRadius r ∧ a.timeOfRadius r ≤ a.capRadius + 2 ∧ (r ≤ a.radiusOffset - 5 * a.constant → a.timeOfRadius r = -9 / 2) ∧
      (a.defaultRadius - 10 ≤ r → a.timeOfRadius r = a.capRadius + 2) ∧ (-2 ≤ a.timeOfRadius r → a.radiusOffset - 2 * a.constant ≤ r)
  exists_iteratedDeriv_smoothStep_log_le : ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ L : ℝ, 3 ≤ L → ∀ t₀, 0 < t₀ → ∀ t ∈ Icc (1 / 2 : ℝ) 2, ∀ j, 1 ≤ j → j ≤ 15 →
    |iteratedDeriv j (fun t => smoothStep (2 * Real.log (t₀ * t / L ^ 3) / Real.log L)) t| ≤ K₀ / Real.log L

def ScheduleProperties (a : DeformationData) : Prop := ContDiff ℝ ∞ DeformationData.widthParameter ∧ ContDiff ℝ ∞ a.foldValue ∧ ContDiff ℝ ∞ a.periodScale ∧ ContDiff ℝ ∞ a.angularPeriod ∧
  ContDiff ℝ ∞ a.productOffsetAlongPath ∧ ContDiff ℝ ∞ a.baseTime ∧ ContDiff ℝ ∞ (fun z : ℝ × ℝ => a.schedule z.1 z.2) ∧
  ContDiff ℝ ∞ (fun s => a.constantData.widthExponent (DeformationData.widthParameter s)) ∧ a.deformationSchedule 0 = 0 ∧ ∀ s, 0 ≤ a.constantData.widthExponent (DeformationData.widthParameter s) ∧ a.foldValue s ∈ Icc a.deformationTime (a.deformationTime + 1) ∧
    (∀ t, a.schedule s t ∈ Icc 0 (a.deformationTime + 1) ∧ (t ≤ a.depth ^ (1 / 5 : ℝ) → 0 < t → a.schedule s t = 0) ∧
      (a.depth ^ (7 / 2 : ℝ) ≤ t ∨ (1 / 6 ≤ s ∧ 2 * a.depth ^ (1 / 5 : ℝ) ≤ t) → a.schedule s t = a.foldValue s) ∧
      (2 * a.depth ^ (1 / 5 : ℝ) ≤ t → a.schedule s t = a.deformationSchedule s + a.deformationTime * (1 - staggeredStep 1 s) * a.upperScaleCutoff t) ∧
      (2 * a.depth ^ (1 / 5 : ℝ) ≤ t → t ≤ a.depth ^ 3 → a.schedule s t = a.deformationSchedule s) ∧ (s ≤ 1 / 6 → a.schedule s t ≤ a.deformationTime)) ∧
    (s ≤ 2 / 6 → DeformationData.widthParameter s = 1 ∧ a.angularPeriod s ≤ 2 / a.depth ^ 4) ∧ (4 / 6 ≤ s → DeformationData.widthParameter s = -1 ∧ a.constantData.widthExponent (DeformationData.widthParameter s) = 0) ∧
    (5 / 6 ≤ s → a.foldValue s = a.deformationTime + 1 ∧ a.periodScale s = (a.depth ^ 3)⁻¹) ∧ (s ≤ 5 / 6 → staggeredStep 6 s = 0) ∧
    (s ≤ 4 / 6 → a.depth⁻¹ ≤ a.periodScale s) ∧ (2 / 6 ≤ s → a.periodScale s ≤ a.depth⁻¹) ∧ (a.depth ^ 3)⁻¹ ≤ a.periodScale s ∧ a.periodScale s ≤ 1 / 100 ∧
    0 < a.angularPeriod s ∧ a.angularPeriod s ≤ 2 / a.depth ∧ |a.productOffsetAlongPath s| ≤ a.constant
def SchedulePropertiesHold : Prop := HoldsForAdmissibleData fun a _ => ScheduleProperties a

def DepthMapProperties (a : DeformationData) : Prop := ∀ s,
  (∀ x ∈ a.domainAwayFromTube, a.pathGeometricChart s x ∈ a.constantData.gluingRegion (DeformationData.widthParameter s) ∧ IsSmoothNear (a.pathGeometricChart s) x ∧ (fderiv ℝ (a.pathGeometricChart s) x).IsInvertible ∧
    (logConformalFactor a.constantData.constants a.constantData.gluing x ≤ a.depth / 10 ^ 7 ∨ BubblingData.height (a.pathGeometricChart s x) ≤ a.depth / 10 ^ 7 →
      BubblingData.height (a.pathGeometricChart s x) = a.lengthOffset + logConformalFactor a.constantData.constants a.constantData.gluing x) ∧
    (∀ x', IsDeckRelated a.constantData.gluing x x' → ∃ j k m, x' = a.constantData.deckTranslation j k m x ∧ a.pathGeometricChart s x' = a.constantData.deckTranslation j k m (a.pathGeometricChart s x)) ∧
    ∀ x' ∈ a.domainAwayFromTube, IsFoldRelated a.constantData.gluing x x' → 9 / 20 * a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x) < a.constantData.shiftedHeight (a.pathGeometricChart s x) ∧
      a.depth / 10 ≤ logConformalFactor a.constantData.constants a.constantData.gluing x ∧ (∀ θ n j k, |n| ≤ 1 → secondComplexCoordinate x ≠ a.collar.collarMap (θ, n) + a.constantData.gluing.torusLattice j k) ∧
      (a.boundConstant + 1 ≤ a.constantData.baseData.depth (secondComplexCoordinate x) ∨ ∀ᶠ t in 𝓝 (BubblingData.height (a.pathGeometricChart s x)), a.schedule s t = a.foldValue s) ∧
      ∀ r : ℂ → ℂ, ∀ᶠ y in 𝓝 x, a.constantData.gluing.IsReflection (secondComplexCoordinate y) (r (secondComplexCoordinate y)) →
        a.pathGeometricChart s (complexPairToRealFourSpace (-conj (realFourSpaceToComplexPair y).1, r (secondComplexCoordinate y))) = a.constantData.foldMap (DeformationData.widthParameter s) r (a.pathGeometricChart s y)) ∧
  ∀ x ∈ a.innerRegion, 2 * a.depth ^ (1 / 20 : ℝ) ≤ BubblingData.height (a.pathGeometricChart s x) ∧ a.constantData.shiftedHeight (a.pathGeometricChart s x) ≤ a.constantData.widthAt (DeformationData.widthParameter s) (a.pathGeometricChart s x) / 2
def GeometricChartPropertiesHold : Prop := HoldsForAdmissibleData fun a _ => DepthMapProperties a

def CollarTubeProperties (a : DeformationData) : Prop := ∀ s,
  (∀ y ∈ truncatedSlab 11, BubblingData.height (a.pathGeometricChart s (a.collar.collarChart y)) = a.constantData.widthOfDepth (DeformationData.widthParameter s) 0 * (1 / 2 - TubeModelGeometry.arctanSinh (y 2) / π) ∧
    a.geometricHeight (DeformationData.widthParameter s) (a.pathGeometricChart s (a.collar.collarChart y)) = y 2 ∧ a.InStrip (a.foldValue s) 0 0 (secondComplexCoordinate (a.collar.collarChart y)) ∧
    a.constantData.stripCoord (a.foldValue s) 0 0 (a.collar.collarChart y) = y 0 ∧
    (∀ t ∈ Icc (BubblingData.height (a.pathGeometricChart s (a.collar.collarChart y)) / 4) (4 * BubblingData.height (a.pathGeometricChart s (a.collar.collarChart y))), a.schedule s t = a.foldValue s) ∧
    a.depth / 10 ^ 6 ≤ logConformalFactor a.constantData.constants a.constantData.gluing (a.collar.collarChart y) ∧ a.geometricCutoff s (a.pathGeometricChart s (a.collar.collarChart y)) = 1) ∧
  (∀ x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing, ∀ j k, a.InStrip (a.foldValue s) j k (secondComplexCoordinate x) → |a.constantData.stripCoord (a.foldValue s) j k x| < 10 →
    a.geometricHeight (DeformationData.widthParameter s) (a.pathGeometricChart s x) < 10 → ∃ y ∈ prongChartDomain, IsDeckRelated a.constantData.gluing (a.collar.collarChart y) x ∧ y 0 = a.constantData.stripCoord (a.foldValue s) j k x ∧
      y 2 = a.geometricHeight (DeformationData.widthParameter s) (a.pathGeometricChart s x)) ∧
  (∀ σ, a.deformationTime ≤ σ → ∀ z ∈ a.constantData.gluing.cuspComplement, ∀ j k j' k', a.InStrip σ j k z → a.InStrip σ j' k' z →
    ((a.constantData.baseData.baseData σ).coord (z + a.constantData.gluing.torusLattice j k)).re = ((a.constantData.baseData.baseData σ).coord (z + a.constantData.gluing.torusLattice j' k')).re) ∧
  ∀ x ∈ domainWithoutTube a.constantData.constants a.constantData.gluing, ∀ y ∈ prongChartDomain, IsDeckOrFoldRelated a.constantData.gluing (a.collar.collarChart y) x → ∃ y' ∈ prongChartDomain, IsDeckRelated a.constantData.gluing (a.collar.collarChart y') x ∧
    evenCoordsNorm y' = evenCoordsNorm y ∧ a.prongCutoff x = TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex y')
def CollarTubePropertiesHold : Prop := HoldsForAdmissibleData fun a _ => CollarTubeProperties a

def TimeCutoffProperties (a : DeformationData) : Prop := ContDiffOn ℝ ∞ a.initialTimeFunction a.domainAwayFromTube ∧ ContDiffOn ℝ ∞ a.terminalTimeFunction a.domainAwayFromTube ∧ ContDiffOn ℝ ∞ a.prongCutoff a.domainAwayFromTube ∧
  ContDiffOn ℝ ∞ (fun z : ℝ × RealFourSpace => a.timeFunction z.1 z.2) (univ ×ˢ a.domainAwayFromTube) ∧ (∀ s, ContDiffOn ℝ ∞ (a.cutoff s) a.domainAwayFromTube) ∧
  (∀ s, ∀ x ∈ a.domainAwayFromTube, 0 ≤ a.cutoff s x ∧ a.cutoff s x ≤ 1 ∧ (-2 ≤ a.timeFunction s x → a.cutoff s x = 1) ∧
    (∀ x' ∈ a.domainAwayFromTube, IsDeckOrFoldRelated a.constantData.gluing x x' → a.timeFunction s x = a.timeFunction s x' ∧ a.cutoff s x = a.cutoff s x') ∧
    (logConformalFactor a.constantData.constants a.constantData.gluing x < 2 * sixteenthRoot a.depth ∨ 2 / 5 * a.depth < a.constantData.baseData.depth (secondComplexCoordinate x) → a.timeFunction s x = a.baseTime s ∧ a.cutoff s x = 1)) ∧
  (∀ s, ∀ y ∈ prongChartDomain, 3 < evenCoordsNorm y → a.timeFunction s (a.collar.collarChart y) = -9 / 2 ∧ a.cutoff s (a.collar.collarChart y) = TubeModelGeometry.outerCutoff (TubeModelGeometry.evenCoordsToComplex y)) ∧
  ∀ s, ∃ x ∈ a.domainAwayFromTube, 0 ≤ a.timeFunction s x
def TimeCutoffPropertiesHold : Prop := HoldsForAdmissibleData fun a _ => TimeCutoffProperties a

def ChartsLiftToDomain (a : DeformationData) : Prop := ∀ s, ∀ x ∈ a.innerRegion, ∀ kv φ e',
  IsBoundedGeometryChart a.constantData (DeformationData.widthParameter s) (a.schedule s) (a.pathGeometricChart s x) a.constant a.boundConstant kv φ e' → ∃ φ' : RealFourSpace → RealFourSpace, φ' 0 = x ∧
    ContDiffOn ℝ ∞ φ' (ball 0 1) ∧ MapsTo φ' (ball 0 1) a.domainAwayFromTube ∧ (∀ ξ ∈ ball (0 : RealFourSpace) 1, a.pathGeometricChart s (φ' ξ) = φ ξ) ∧
    (∀ ξ ∈ ball (0 : RealFourSpace) 1, IsOrientedOrthogonalNormalizingIf (frameChangeDerivative e' (a.pulledBackFrame s) φ' ξ) True) ∧
    ∀ n, MultiplicityLe (Quot.mk a.constantData.DeckRelated ∘ φ) (ball 0 1) n → MultiplicityLe (Quot.mk (IsDeckOrFoldRelated a.constantData.gluing) ∘ φ') (ball 0 1) (2 * n)
def ChartsLiftToDomainHold : Prop := HoldsForAdmissibleData fun a _ => ChartsLiftToDomain a

def CutoffGradientBounds (a : DeformationData) (C' : ℝ) : Prop := ∀ s, ∀ x ∈ a.innerRegion, ∀ kv φ e' (φ' : RealFourSpace → RealFourSpace),
  IsBoundedGeometryChart a.constantData (DeformationData.widthParameter s) (a.schedule s) (a.pathGeometricChart s x) a.constant a.boundConstant kv φ e' → φ' 0 = x → ContDiffOn ℝ ∞ φ' (ball 0 1) →
  MapsTo φ' (ball 0 1) a.domainAwayFromTube → (∀ ξ ∈ ball (0 : RealFourSpace) 1, a.pathGeometricChart s (φ' ξ) = φ ξ) →
  ‖fderiv ℝ (a.cutoff s ∘ φ') 0‖ ≤ C' ∧ ∀ ξ ∈ ball (0 : RealFourSpace) 1, ‖fderiv ℝ (a.timeFunction s ∘ φ') ξ‖ ≤ (4 * a.constant)⁻¹
def CutoffGradientBoundsHold : Prop := HoldsForAdmissibleData CutoffGradientBounds

def ChartExistenceAndWeightBound (a : DeformationData) : Prop := ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ a.innerRegion, (a.timeFunction s x ≤ a.capRadius ∨ s = 0 →
    ∃ kv, a.constantData.HasQuasiChart (DeformationData.widthParameter s) (a.schedule s) (a.pathGeometricChart s x) a.constant a.boundConstant kv ∧ ((∃ᶠ y in 𝓝 x, a.cutoff s y ≠ 0) →
      kv ∧ ∀ᶠ y in 𝓝 (a.pathGeometricChart s x), a.constantData.interpolationWeight (DeformationData.widthParameter s) y = 1)) ∧
  (-2 ≤ a.timeFunction s x → ∀ (n : ℕ) (m : ℝ), (n : ℝ) ≤ (1 + BubblingData.height (a.pathGeometricChart s x)) * m →
    a.constantData.BaseMultiplicityBound a.boundConstant (a.schedule s (BubblingData.height (a.pathGeometricChart s x))) (secondComplexCoordinate x) m → a.weight s * (2 * n : ℕ) ≤ 1)
def ChartExistenceAndWeightBoundHold : Prop := HoldsForAdmissibleData fun a _ => ChartExistenceAndWeightBound a

end MonopoleEquations.BubbleGluing
