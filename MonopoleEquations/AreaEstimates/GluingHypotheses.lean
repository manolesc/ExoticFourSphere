import MonopoleEquations.AreaEstimates.BaseGeometryConditions
open scoped Manifold ContDiff Topology Real ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.BubbleGluing MonopoleEquations.BubbleGluing.BaseGeometryConditions

def fundamentalRectangle (l : ℝ) : Set ℂ := {z | realLatticeIndex l z = 0 ∧ imagLatticeIndex z = 0}
namespace LengthIndependentData
variable (P : LengthIndependentData)
def logDepth (L : ℝ) : ℝ := 1 + Real.log (L / P.baseModulus)
def totalDepth (L : ℝ) : ℝ := P.logDepth L + 7
def shiftedDepth (L s : ℝ) : ℝ := P.cutoff (s - 1) - P.logDepth L
def interpolatedCollarLength (L s : ℝ) : ℝ := P.collarLength P.baseBound + BubbleGluing.smoothStep (s - P.totalDepth L) * (2 * π * L ^ 3 - P.collarLength P.baseBound)
def interpolatedBound (L s : ℝ) : ℝ := P.interpolatedCollarLength L s - P.halfBaseModulus - 2 * P.sliceParam
def normalizedScale (L x : ℝ) : ℝ := periodicNeckRescale P.profile P.profileInv L P.baseModulus x / P.baseModulus
def lengthFamily (g : GluingData) : BaseDataFamily where
  baseData s := pullback (P.modulusChange g.depth P.baseModulus) (P.fibreData (scaleParameter P.constants g.depth) (P.shiftedDepth g.depth s) (P.interpolatedBound g.depth s))
  depth := P.cuspDepthOfData ∘ P.modulusChange g.depth P.baseModulus
  deformationTime := P.totalDepth g.depth
  periodScale s := 2 * π / P.interpolatedCollarLength g.depth s
  offsetCoeff _ := P.massConst
  periods s := P.periodLatticePoint (P.shiftedDepth g.depth s) (P.interpolatedBound g.depth s)
  exceptionalSet := g.cuspComplement ∩ fundamentalRectangle g.depth
  stripMargin := P.collarMargin
def collarMap (p : ℝ × ℝ) : ℂ := (p.2 * P.basePuncture / 48 - P.baseModulus / 2 * P.twists.angularTwist (2 * p.1) : ℝ) + (2 * p.1 : ℝ) * I
def collarMapAtDepth (g : GluingData) (p : ℝ × ℝ) : ℂ := P.modulusChange P.baseModulus g.depth (P.collarMap p)
structure GluingHypotheses (g : GluingData) : Prop where
  standardHypotheses : P.StandardHypotheses
  isAdmissible : g.IsAdmissible
  params_eq : g.params = P.constants.parameters
  twists_eq : g.twists = P.twists
  areaCoord_eq : g.areaCoord = P.normalizedScale g.depth
  le_depth : 1000 * (P.baseModulus + P.collarLength P.baseBound) ≤ g.depth

structure PathParameterBounds (L : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ (P.shiftedDepth L) ∧ ContDiff ℝ ∞ (P.interpolatedBound L) ∧ ContDiff ℝ ∞ (P.interpolatedCollarLength L)
  collarLength_spec : ∀ s, P.collarLength (P.interpolatedBound L s) = P.interpolatedCollarLength L s ∧ P.collarLength P.baseBound ≤ P.interpolatedCollarLength L s ∧ P.IsOccurringParam (P.shiftedDepth L s) (P.interpolatedBound L s) ∧
    (s ≤ P.totalDepth L → P.interpolatedBound L s = P.baseBound) ∧ (P.totalDepth L + 1 ≤ s → P.interpolatedCollarLength L s = 2 * π * L ^ 3)
  monotone : Monotone (P.interpolatedCollarLength L) ∧ Monotone (P.shiftedDepth L) ∧ ∀ s s', |P.shiftedDepth L s - P.shiftedDepth L s'| ≤ |s - s'|
  rampTime_spec : ∀ s, (s ≤ 0 → P.shiftedDepth L s = -P.logDepth L) ∧ (2 ≤ s → P.shiftedDepth L s = s - 1 - P.logDepth L) ∧
    (P.totalDepth L ≤ s ↔ 6 ≤ P.shiftedDepth L s) ∧ P.rampedModulus (P.shiftedDepth L s) ≤ L ∧ P.rampedModulus (P.shiftedDepth L 0) = L
  scaleParameter_spec : P.InScaleRange (scaleParameter P.constants L) ∧ scaleParameter P.constants L = scaleOfModulus P.constants L ∧ 0 < scaleParameter P.constants L ∧ 2 ≤ P.logDepth L ∧ 10 < P.baseModulus ∧ P.baseModulus ≤ L
def IsStationaryAfterSix : Prop := ∀ t τ B, 6 ≤ τ → P.fibreData t τ B = P.fibreData t 6 B ∧ P.periodLatticePoint τ B = P.periodLatticePoint 6 B ∧ ∀ x,
    P.complexCoordinate τ B x = (periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B (x.re + P.baseModulus / 2 * P.twists.angularTwist x.im) : ℝ) +
      (x.im + 4 * π / 3 * (1 - quasiPeriodicStep P.basePuncture P.halfBaseModulus (x.re + P.baseModulus / 2 * P.twists.angularTwist x.im)) : ℝ) * I

structure CoordinateCorrespondence (g : GluingData) : Prop where
  contDiff_modulusChange : ContDiff ℝ ∞ (P.modulusChange g.depth P.baseModulus) ∧ ContDiff ℝ ∞ (P.modulusChange P.baseModulus g.depth) ∧
    (∀ z, P.modulusChange P.baseModulus g.depth (P.modulusChange g.depth P.baseModulus z) = z) ∧ ∀ x, P.modulusChange g.depth P.baseModulus (P.modulusChange P.baseModulus g.depth x) = x
  modulusChange_add_lattice : ∀ j k, g.torusLattice j k = rectangularLatticePoint g.depth j k ∧ ∀ z, P.modulusChange g.depth P.baseModulus (z + g.torusLattice j k) = P.modulusChange g.depth P.baseModulus z + rectangularLatticePoint P.baseModulus j k
  normalizedBaseCoord_eq : ∀ z, g.normalizedBaseCoord z = conj (twistCoordOfLog g.depth z) ∧ conj (g.twistedBaseCoord z) = P.radialTwistMap 1 (twistCoordOfLog g.depth z)
  twistCoordOfLog_near_zero : ∀ z : ℂ, ‖z‖ < 1 → (3 * Real.exp (-(2 * g.depth)) ≤ ‖localCoordAtOne (exp z)‖ ∧
      3 * Real.exp (-(2 * P.baseModulus)) ≤ ‖localCoordAtOne (exp (P.modulusChange g.depth P.baseModulus z))‖) ∨ twistCoordOfLog P.baseModulus (P.modulusChange g.depth P.baseModulus z) = twistCoordOfLog g.depth z
  cuspDepth_modulusChange : ∀ z, P.cuspDepthOfData (P.modulusChange g.depth P.baseModulus z) = cuspDepth P.constants g.depth z
  mem_cuspComplement_iff : ∀ z, (z ∈ g.cuspComplement ↔ P.modulusChange g.depth P.baseModulus z ∈ offPunctures P.baseModulus ∧ P.cuspDepthOfData (P.modulusChange g.depth P.baseModulus z) < g.depth / 2) ∧
    (z ∈ g.cuspComplementBoundedLog ↔ P.modulusChange g.depth P.baseModulus z ∈ offPunctures P.baseModulus ∧ P.cuspDepthOfData (P.modulusChange g.depth P.baseModulus z) ≤ 12 / 25 * g.depth) ∧
    (z ∈ g.cuspComplement → scaleParameter P.constants g.depth * (P.constants.lengthOffset + P.cuspDepthOfData (P.modulusChange g.depth P.baseModulus z)) ≤ 1 / 2 ∧
      P.modulusChange g.depth P.baseModulus z ∈ P.densityDomain (scaleParameter P.constants g.depth))
  isOpen_cuspComplement : IsOpen g.cuspComplement
  isReflection_iff : ∀ z z', g.IsReflection z z' ↔ P.modulusChange g.depth P.baseModulus z' = P.reflection (P.modulusChange g.depth P.baseModulus z)
  twistedCoordinate_modulusChange : ∀ z, P.twistedCoordinate g.depth 1 (P.modulusChange g.depth P.baseModulus z) = latticeTransplant g.depth (scaledBubbleTwist P.twists.radialTwist g.depth 1) z
  mem_fundamentalRectangle_iff : ∀ z, z ∈ fundamentalRectangle g.depth ↔ P.modulusChange g.depth P.baseModulus z ∈ fundamentalRectangle P.baseModulus

def areaDensity (t τ B : ℝ) (x : ℂ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (P.density t τ B x) * |(fderiv ℝ (P.complexCoordinate τ B) x).det|)
def densityRegion (t : ℝ) : Set ℂ := {x ∈ fundamentalRectangle P.baseModulus ∩ offPunctures P.baseModulus | t * (P.constants.lengthOffset + P.cuspDepthOfData x) ≤ 1 / 2}
def EventualCuspAreaDecay : Prop := ∃ b₂ C : ℝ, ∀ t τ B, P.InScaleRange t → P.IsOccurringParam τ B → ∀ b, b₂ ≤ b →
  ∫⁻ x in P.densityRegion t ∩ {x | b ≤ P.cuspDepthOfData x}, P.areaDensity t τ B x ≤ ENNReal.ofReal (C / (1 + b))
def BoundedAreaEarlyTime : Prop := ∀ b, ∃ C : ℝ, ∀ t, P.InScaleRange t → ∀ τ ∈ Icc (0 : ℝ) 6,
  ∫⁻ x in P.densityRegion t ∩ {x | P.cuspDepthOfData x ≤ b}, P.areaDensity t τ P.baseBound x ≤ ENNReal.ofReal C
def BoundedAreaTimeSix : Prop := ∀ b, ∃ C : ℝ, ∀ t, P.InScaleRange t → ∀ B, P.baseBound ≤ B →
  ∫⁻ x in P.densityRegion t ∩ {x | P.cuspDepthOfData x ≤ b}, P.areaDensity t 6 B x ≤ ENNReal.ofReal C
def UniformInitialAreaBound (T : ℝ → ℝ → Set ℂ) : Prop := ∃ C : ℝ, ∀ t l, P.InScaleRange t → P.baseModulus ≤ l →
  ∫⁻ W in fundamentalRectangle l ∩ offPunctures l ∩ T t l, ENNReal.ofReal (Real.exp (initialDensity P.constants l t W)) ≤ ENNReal.ofReal C
def InitialAreaBoundFarRe : Prop := P.UniformInitialAreaBound fun _ _ => {W | P.constants.terminalDepth + 1 ≤ 2 * |W.re|}
def InitialAreaBoundNeck : Prop := P.UniformInitialAreaBound fun _ l => {W | ‖W‖ < 1 ∧ W ≠ 0 ∧ P.constants.terminalDepth + 1 ≤ -logNorm (localCoordAtOne (exp W)) ∧
  -logNorm (localCoordAtOne (exp W)) ≤ 2 * l - (P.constants.terminalDepth + 1)}
def InitialAreaBoundCentral : Prop := P.UniformInitialAreaBound fun _ _ => {W | 2 * |W.re| ≤ P.constants.terminalDepth + 1 ∧ W ≠ 0 ∧ -logNorm (localCoordAtOne (exp W)) ≤ P.constants.terminalDepth + 1}
def InitialAreaBoundDeepCusp : Prop := ∀ b, P.UniformInitialAreaBound fun t l => {W | ‖W‖ < 1 ∧ (W = 0 ∨ 2 * l - (P.constants.terminalDepth + 1) ≤ -logNorm (localCoordAtOne (exp W))) ∧
  cuspDepth P.constants l W ≤ b ∧ t * (P.constants.lengthOffset + cuspDepth P.constants l W) ≤ 1 / 2}
def UniformCuspAreaDecay : Prop := ∃ C : ℝ, ∀ t τ B, P.InScaleRange t → P.IsOccurringParam τ B → ∀ b, 0 ≤ b →
  ∫⁻ x in P.densityRegion t ∩ {x | b ≤ P.cuspDepthOfData x}, P.areaDensity t τ B x ≤ ENNReal.ofReal (C / (1 + b))
end LengthIndependentData

def HoldsForAllConstants (Q : ConstantChoice → GluingData → (ℝ × ℝ → ℂ) → BaseDataFamily → ℝ → Prop) : Prop :=
  ∀ (P : LengthIndependentData) (g : GluingData), P.GluingHypotheses g → ∀ C, Q P.constants g (P.collarMapAtDepth g) (P.lengthFamily g) C
def HoldsForLargeConstants (H : LengthIndependentData → Prop) (Q : ConstantChoice → GluingData → (ℝ × ℝ → ℂ) → BaseDataFamily → ℝ → Prop) : Prop :=
  ∀ P : LengthIndependentData, P.StandardHypotheses → H P → ∃ C₀ L₀ : ℝ, ∀ C, C₀ ≤ C → ∀ g : GluingData, P.GluingHypotheses g → L₀ ≤ g.depth →
    Q P.constants g (P.collarMapAtDepth g) (P.lengthFamily g) C

def LateTimeIndependence : Prop := ∀ P : LengthIndependentData, P.StandardHypotheses → P.IsStationaryAfterSix
def DepthParameterHypotheses : Prop := ∀ (P : LengthIndependentData) (g : GluingData), P.GluingHypotheses g → P.PathParameterBounds g.depth
def GluingDictionary : Prop := ∀ (P : LengthIndependentData) (g : GluingData), P.GluingHypotheses g → P.CoordinateCorrespondence g
def EventuallyExistsGluingData : Prop := ∀ P : LengthIndependentData, P.StandardHypotheses → TubeAtlas P.constants.parameters → ∀ᶠ L in atTop, ∃ g : GluingData, g.depth = L ∧ P.GluingHypotheses g
def CollarConditions : Prop := HoldsForAllConstants fun c g D B C => HasCollar c g D B C ∧ CollarCoord c g D B C
def CoveringConditions : Prop := HoldsForAllConstants fun c g D B C => CuspComplementCoveredByRegions c g D B C ∧ DepthZeroOnSheet c g D B C ∧ DepthOnLatticeDisk c g D B C ∧
  DepthReflectionInvariant c g D B C ∧ FundamentalDomain c g D B C
def RegularityConditions : Prop := HoldsForAllConstants fun c g D B C => CoordSmooth c g D B C ∧ LogDensitySmooth c g D B C ∧ PhaseDifferentialSmooth c g D B C ∧ DepthPeriodOffsetSmooth c g D B C ∧
  ConstantOutsideDeformationTime c g D B C ∧ CoordInjOn c g D B C ∧ PhaseDifferentialLocallyExact c g D B C ∧ LatticeEquivariant c g D B C ∧ ConnectionFormAfterDeformation c g D B C
def SheetNormalForm : Prop := HoldsForAllConstants SheetCoordNormalForm
def LatticeDiskNormalForm : Prop := HoldsForAllConstants LatticeDiskCoordNormalForm
def CuspConditions : Prop := HoldsForLargeConstants (fun _ => True) CuspCoordNormalForm
def ReflectionConditions : Prop := HoldsForAllConstants fun c g D B C => ReflectionAntiholomorphic c g D B C ∧ ReflectionCoordRe c g D B C ∧ ReflectionOnStrip c g D B C ∧
  ExactStrip c g D B C
def NumericalBounds : Prop := HoldsForLargeConstants (fun _ => True) fun c g D B C => DeformationTimeMarginBounds c g D B C ∧ PeriodScaleBounds c g D B C ∧ PeriodScaleAntitone c g D B C
def ChartConditions : Prop := HoldsForLargeConstants (fun P => P.HasUniformTimeCharts ∧ P.HasEndCharts) UniformChartBounds
def AreaBoundCondition : Prop := HoldsForLargeConstants LengthIndependentData.UniformCuspAreaDecay AreaBound
def CuspAreaEstimate : Prop := ∀ P : LengthIndependentData, P.StandardHypotheses → P.EventualCuspAreaDecay
def EndAreaEstimate : Prop := ∀ P : LengthIndependentData, P.StandardHypotheses → P.HasLocalEndModel → P.BoundedAreaTimeSix
def NeckAreaEstimates : Prop := ∀ P : LengthIndependentData, P.StandardHypotheses → P.InitialAreaBoundFarRe ∧ P.InitialAreaBoundNeck
def SheetAreaEstimate : Prop := ∀ P : LengthIndependentData, P.StandardHypotheses → P.InitialAreaBoundCentral
def LatticeDiskAreaEstimate : Prop := ∀ P : LengthIndependentData, P.StandardHypotheses → P.InitialAreaBoundDeepCusp
def UniformAreaBound : Prop := ∀ P : LengthIndependentData, P.StandardHypotheses → P.HasLocalEndModel → P.UniformCuspAreaDecay

end MonopoleEquations.SurfaceDegenerationHypotheses
