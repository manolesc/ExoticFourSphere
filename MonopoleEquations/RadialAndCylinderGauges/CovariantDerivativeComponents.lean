import MonopoleEquations.RadialAndCylinderGauges.RegularSolutionCount
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
namespace PlanarFieldEquations
section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
def derivAlongReal (f : ℂ → A) (z : ℂ) : A := fderiv ℝ f z 1
def derivAlongImag (f : ℂ → A) (z : ℂ) : A := fderiv ℝ f z Complex.I
end
def imaginaryUnitAction (k : Fin 3) : MatterSpace →L[ℝ] MatterSpace := bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits k)
abbrev infinitesimalRepresentation : GaugeAlgebra →L[ℝ] MatterSpace →L[ℝ] MatterSpace := bifundamentalDoubletFirstRep.infinitesimalAction
def potentialRe (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) : GaugeAlgebra := Real.exp (m.logConformalFactor z) • (c z).fst 0
def potentialIm (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) : GaugeAlgebra := Real.exp (m.logConformalFactor z) • (c z).fst 2
def firstFiberPotential (c : ℂ → FieldSpace) (z : ℂ) : GaugeAlgebra := (c z).fst 1
def secondFiberPotential (c : ℂ → FieldSpace) (z : ℂ) : GaugeAlgebra := (c z).fst 3
def spinorField (c : ℂ → FieldSpace) (z : ℂ) : MatterSpace := (c z).snd
def adjointCovDerivRe (m : WarpedMetric) (c : ℂ → FieldSpace) (f : ℂ → GaugeAlgebra) (z : ℂ) : GaugeAlgebra := derivAlongReal f z + InfinitesimalGaugeAlgebra.bracket (potentialRe m c z) (f z)
def adjointCovDerivIm (m : WarpedMetric) (c : ℂ → FieldSpace) (f : ℂ → GaugeAlgebra) (z : ℂ) : GaugeAlgebra := derivAlongImag f z + InfinitesimalGaugeAlgebra.bracket (potentialIm m c z) (f z)
def matterCovDerivRe (m : WarpedMetric) (c : ℂ → FieldSpace) (f : ℂ → MatterSpace) (z : ℂ) : MatterSpace := derivAlongReal f z + infinitesimalRepresentation (potentialRe m c z) (f z)
def matterCovDerivIm (m : WarpedMetric) (c : ℂ → FieldSpace) (f : ℂ → MatterSpace) (z : ℂ) : MatterSpace := derivAlongImag f z + infinitesimalRepresentation (potentialIm m c z) (f z)
def curvatureReIm (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) : GaugeAlgebra :=
  derivAlongReal (potentialIm m c) z - derivAlongImag (potentialRe m c) z + InfinitesimalGaugeAlgebra.bracket (potentialRe m c z) (potentialIm m c z)
def logFirstFiberWarp (m : WarpedMetric) (z : ℂ) : ℝ := Real.log (m.firstFiberWarp z)
def logSecondFiberWarp (m : WarpedMetric) (z : ℂ) : ℝ := Real.log (m.secondFiberWarp z)
def logConformalWarpProduct (m : WarpedMetric) (z : ℂ) : ℝ := m.logConformalFactor z + Real.log (m.fiberWarpProduct z)
def scaledChiralOperator (m : WarpedMetric) (c : ℂ → FieldSpace) (f : ℂ → MatterSpace) (z : ℂ) : MatterSpace :=
  matterCovDerivRe m c f z - imaginaryUnitAction 1 (matterCovDerivIm m c f z) + (1 / 2 : ℝ) • (derivAlongReal (logConformalWarpProduct m) z • f z - derivAlongImag (logConformalWarpProduct m) z • imaginaryUnitAction 1 (f z)) -
    Real.exp (m.logConformalFactor z) • (imaginaryUnitAction 0 (infinitesimalRepresentation (firstFiberPotential c z) (f z)) + imaginaryUnitAction 2 (infinitesimalRepresentation (secondFiberPotential c z) (f z)))
def curvatureReFirstFiber (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) : GaugeAlgebra := adjointCovDerivRe m c (firstFiberPotential c) z + derivAlongReal (logFirstFiberWarp m) z • firstFiberPotential c z
def curvatureImFirstFiber (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) : GaugeAlgebra := adjointCovDerivIm m c (firstFiberPotential c) z + derivAlongImag (logFirstFiberWarp m) z • firstFiberPotential c z
def curvatureReSecondFiber (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) : GaugeAlgebra := adjointCovDerivRe m c (secondFiberPotential c) z + derivAlongReal (logSecondFiberWarp m) z • secondFiberPotential c z
def curvatureImSecondFiber (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) : GaugeAlgebra := adjointCovDerivIm m c (secondFiberPotential c) z + derivAlongImag (logSecondFiberWarp m) z • secondFiberPotential c z
def scaledPolarizedMomentMap (t : GaugeFactor 2 2 → ℝ) (v w : MatterSpace) (k : Fin 3) : GaugeAlgebra := InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.polarizedMomentMap k v w)
def couplingWeightedInner (t : GaugeFactor 2 2 → ℝ) (ξ η : GaugeAlgebra) : ℝ := ∑ α : GaugeAlgebraBasisIndex 2 2, ξ α * η α / t α.factor
def spinorCovariantDeriv (m : WarpedMetric) (c : ℂ → FieldSpace) (f : ℂ → MatterSpace) (z : ℂ) : CotangentTensor MatterSpace :=
  covariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (fun x => f (planeComplexCoord x)) (complexEmbedding z)
def equationWeightedNormSq (t : GaugeFactor 2 2 → ℝ) (y : EquationSpace) : ℝ := 2 * ‖y.snd‖ ^ 2 + couplingWeightedNormSq t y.fst
def weightedFirstFiberPotential (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) : GaugeAlgebra := m.firstFiberWarp z • firstFiberPotential c z
def weightedSecondFiberPotential (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) : GaugeAlgebra := m.secondFiberWarp z • secondFiberPotential c z
def spinorCurrent (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c : ℂ → FieldSpace) (j : Fin 4) (z : ℂ) : ℝ :=
  ⟪bifundamentalDoubletFirstRep.symbol j (spinorField c z), (fieldEquations t m c z).snd⟫ - ⟪spinorField c z, spinorCovariantDeriv m c (spinorField c) z j⟫
def sumOfSquaresCurrentRe (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) : ℝ :=
  4 * couplingWeightedInner t (weightedFirstFiberPotential m c z) (adjointCovDerivIm m c (weightedSecondFiberPotential m c) z) + 2 * m.fiberWarpProduct z * Real.exp (m.logConformalFactor z) * spinorCurrent t m c 0 z
def sumOfSquaresCurrentIm (t : GaugeFactor 2 2 → ℝ) (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) : ℝ :=
  -4 * couplingWeightedInner t (weightedFirstFiberPotential m c z) (adjointCovDerivRe m c (weightedSecondFiberPotential m c) z) + 2 * m.fiberWarpProduct z * Real.exp (m.logConformalFactor z) * spinorCurrent t m c 2 z
def quadraticPart (t : GaugeFactor 2 2 → ℝ) (v : FieldSpace) : EquationSpace := bifundamentalDoubletFirstRep.equationQuadraticPart t v v
def deformationFirstOrderPart (m : WarpedMetric) (c v : ℂ → FieldSpace) (z : ℂ) : DeformationTarget :=
  WithLp.toLp 2 (codiffSelfDualOperator m.orthonormalFrame (adjointConnection (liftedPotential c)) (liftedPotential v) (complexEmbedding z), bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (liftedSpinor v) (complexEmbedding z))
def deformationMassPart (t : GaugeFactor 2 2 → ℝ) (Φ : MatterSpace) (v : FieldSpace) : DeformationTarget :=
  WithLp.toLp 2 (WithLp.toLp 2 (-(2 : ℝ) • InfinitesimalGaugeAlgebra.couplingScale t (bifundamentalDoubletFirstRep.infinitesimalActionDual Φ v.snd), -(2 : ℝ) • bifundamentalDoubletFirstRep.scaledMomentMap t Φ v.snd),
    ∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation (v.fst i) Φ))
def deformationWeightedInner (t : GaugeFactor 2 2 → ℝ) (w w' : DeformationTarget) : ℝ :=
  couplingWeightedInner t w.fst.fst w'.fst.fst + ∑ a, couplingWeightedInner t (w.fst.snd a) (w'.fst.snd a) + 2 * ⟪w.snd, w'.snd⟫
def linearizedSpinorCurrent (c v : ℂ → FieldSpace) (j : Fin 4) (z : ℂ) : ℝ :=
  ⟪bifundamentalDoubletFirstRep.symbol j (v z).snd, ∑ i, bifundamentalDoubletFirstRep.symbol i (infinitesimalRepresentation ((v z).fst i) (c z).snd)⟫
structure ConformalCoordChange (U : Set ℂ) (m : WarpedMetric) (U' : Set ℂ) (m' : WarpedMetric) (ψ : ℂ → ℂ) (α : ℂ → ℝ) : Prop where
  isSmoothPositiveOn_source : m.IsSmoothPositiveOn U
  isSmoothPositiveOn_target : m'.IsSmoothPositiveOn U'
  differentiableOn : DifferentiableOn ℂ ψ U
  mapsTo : Set.MapsTo ψ U U'
  contDiffOn_arg : ContDiffOn ℝ ∞ α U
  deriv_eq : ∀ z ∈ U, deriv ψ z = Real.exp (m.logConformalFactor z - m'.logConformalFactor (ψ z)) * Complex.exp (α z * Complex.I)
  firstFiberWarp_eq : ∀ z ∈ U, m.firstFiberWarp z = m'.firstFiberWarp (ψ z)
  secondFiberWarp_eq : ∀ z ∈ U, m.secondFiberWarp z = m'.secondFiberWarp (ψ z)
def fieldPullback (ψ : ℂ → ℂ) (k : ℂ → SpinGaugeMonoid 2 2) (c : ℂ → FieldSpace) (z : ℂ) : FieldSpace := fieldSymmetryAction (k z) (c (ψ z))
def negConj (z : ℂ) : ℂ := -(starRingEnd ℂ z)
end PlanarFieldEquations
open PlanarFieldEquations

def WarpedFrameFormulas : Prop := ∀ (m : WarpedMetric) (U : Set ℂ), WarpedMetric.IsSmoothPositiveOn m U →
  (m.orthonormalFrame.IsSmoothOn (planeComplexCoord ⁻¹' U) ∧ (∀ z, planeComplexCoord (complexEmbedding z) = z) ∧ ContDiff ℝ ∞ planeComplexCoord ∧
  ∀ x, planeComplexCoord x ∈ U → m.orthonormalFrame.volumeDensity x = m.volumeDensity (planeComplexCoord x) ∧ m.orthonormalFrame.scalarCurvature x = m.scalarCurvature (planeComplexCoord x) ∧
  (∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A), DifferentiableAt ℝ f (planeComplexCoord x) →
    m.orthonormalFrame.directionalDeriv 0 (fun y => f (planeComplexCoord y)) x = Real.exp (-m.logConformalFactor (planeComplexCoord x)) • derivAlongReal f (planeComplexCoord x) ∧ m.orthonormalFrame.directionalDeriv 1 (fun y => f (planeComplexCoord y)) x = 0 ∧
    m.orthonormalFrame.directionalDeriv 2 (fun y => f (planeComplexCoord y)) x = Real.exp (-m.logConformalFactor (planeComplexCoord x)) • derivAlongImag f (planeComplexCoord x) ∧ m.orthonormalFrame.directionalDeriv 3 (fun y => f (planeComplexCoord y)) x = 0) ∧
  (∀ i j k, m.orthonormalFrame.structureCoeff i j k x = Real.exp (-m.logConformalFactor (planeComplexCoord x)) *
    (![![![0, 0, 0, 0], ![0, -derivAlongReal (logFirstFiberWarp m) (planeComplexCoord x), 0, 0], ![derivAlongImag m.logConformalFactor (planeComplexCoord x), 0, -derivAlongReal m.logConformalFactor (planeComplexCoord x), 0], ![0, 0, 0, -derivAlongReal (logSecondFiberWarp m) (planeComplexCoord x)]],
      ![![0, derivAlongReal (logFirstFiberWarp m) (planeComplexCoord x), 0, 0], ![0, 0, 0, 0], ![0, derivAlongImag (logFirstFiberWarp m) (planeComplexCoord x), 0, 0], ![0, 0, 0, 0]],
      ![![-derivAlongImag m.logConformalFactor (planeComplexCoord x), 0, derivAlongReal m.logConformalFactor (planeComplexCoord x), 0], ![0, -derivAlongImag (logFirstFiberWarp m) (planeComplexCoord x), 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -derivAlongImag (logSecondFiberWarp m) (planeComplexCoord x)]],
      ![![0, 0, 0, derivAlongReal (logSecondFiberWarp m) (planeComplexCoord x)], ![0, 0, 0, 0], ![0, 0, 0, derivAlongImag (logSecondFiberWarp m) (planeComplexCoord x)], ![0, 0, 0, 0]]] i j k : ℝ)) ∧
  ∀ i, m.orthonormalFrame.selfDualConnectionForm x i = (Real.exp (-m.logConformalFactor (planeComplexCoord x)) / 2) •
    ![-derivAlongImag m.logConformalFactor (planeComplexCoord x) • imaginaryUnits 1, derivAlongReal (logFirstFiberWarp m) (planeComplexCoord x) • imaginaryUnits 0 - derivAlongImag (logFirstFiberWarp m) (planeComplexCoord x) • imaginaryUnits 2, derivAlongReal m.logConformalFactor (planeComplexCoord x) • imaginaryUnits 1,
      derivAlongImag (logSecondFiberWarp m) (planeComplexCoord x) • imaginaryUnits 0 + derivAlongReal (logSecondFiberWarp m) (planeComplexCoord x) • imaginaryUnits 2] i)

def WarpedCurvatureDivergenceFormulas : Prop := ∀ (m : WarpedMetric) (U : Set ℂ), WarpedMetric.IsSmoothPositiveOn m U → (∀ z ∈ U,
  m.scalarCurvature z = Real.exp (-2 * m.logConformalFactor z) * (-2 * (derivAlongReal (derivAlongReal m.logConformalFactor) z + derivAlongImag (derivAlongImag m.logConformalFactor) z) -
    2 * (derivAlongReal (derivAlongReal m.firstFiberWarp) z + derivAlongImag (derivAlongImag m.firstFiberWarp) z) / m.firstFiberWarp z - 2 * (derivAlongReal (derivAlongReal m.secondFiberWarp) z + derivAlongImag (derivAlongImag m.secondFiberWarp) z) / m.secondFiberWarp z -
    2 * (derivAlongReal m.firstFiberWarp z * derivAlongReal m.secondFiberWarp z + derivAlongImag m.firstFiberWarp z * derivAlongImag m.secondFiberWarp z) / m.fiberWarpProduct z) ∧
  ∀ w : ℂ → RealFourSpace, DifferentiableAt ℝ w z → m.volumeDensity z * divergence m.orthonormalFrame (0 : Connection ℝ) (fun x => w (planeComplexCoord x)) (complexEmbedding z) =
    derivAlongReal (fun y => m.fiberWarpProduct y * Real.exp (m.logConformalFactor y) * w y 0) z + derivAlongImag (fun y => m.fiberWarpProduct y * Real.exp (m.logConformalFactor y) * w y 2) z)

def FieldEquationsCoordFormulas : Prop := ∀ (m : WarpedMetric) (U : Set ℂ), WarpedMetric.IsSmoothPositiveOn m U →
  (∀ (t : GaugeFactor 2 2 → ℝ) (c : ℂ → FieldSpace), ∀ z ∈ U, DifferentiableAt ℝ c z →
  Real.exp (m.logConformalFactor z) • (fieldEquations t m c z).snd = scaledChiralOperator m c (spinorField c) z ∧
  Real.exp (m.logConformalFactor z) • (fieldEquations t m c z).fst 0 = curvatureReFirstFiber m c z + curvatureImSecondFiber m c z - Real.exp (m.logConformalFactor z) • scaledPolarizedMomentMap t (spinorField c z) (spinorField c z) 0 ∧
  Real.exp (2 * m.logConformalFactor z) • (fieldEquations t m c z).fst 1 = curvatureReIm m c z +
    Real.exp (2 * m.logConformalFactor z) • (InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (firstFiberPotential c z) - scaledPolarizedMomentMap t (spinorField c z) (spinorField c z) 1) ∧
  Real.exp (m.logConformalFactor z) • (fieldEquations t m c z).fst 2 = curvatureReSecondFiber m c z - curvatureImFirstFiber m c z - Real.exp (m.logConformalFactor z) • scaledPolarizedMomentMap t (spinorField c z) (spinorField c z) 2 ∧
  Real.exp (m.logConformalFactor z) • antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z) 0 = curvatureReFirstFiber m c z - curvatureImSecondFiber m c z ∧
  Real.exp (2 * m.logConformalFactor z) • antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z) 1 =
    curvatureReIm m c z - Real.exp (2 * m.logConformalFactor z) • InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (firstFiberPotential c z) ∧
  Real.exp (m.logConformalFactor z) • antiSelfDualFieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding z) 2 = curvatureReSecondFiber m c z + curvatureImFirstFiber m c z ∧
  ∀ f : ℂ → MatterSpace, DifferentiableAt ℝ f z →
    Real.exp (m.logConformalFactor z) • bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (fun x => f (planeComplexCoord x)) (complexEmbedding z) = scaledChiralOperator m c f z ∧
    Real.exp (m.logConformalFactor z) • spinorCovariantDeriv m c f z 0 = matterCovDerivRe m c f z - (derivAlongImag m.logConformalFactor z / 2) • imaginaryUnitAction 1 (f z) ∧
    Real.exp (m.logConformalFactor z) • spinorCovariantDeriv m c f z 2 = matterCovDerivIm m c f z + (derivAlongReal m.logConformalFactor z / 2) • imaginaryUnitAction 1 (f z) ∧
    spinorCovariantDeriv m c f z 1 = infinitesimalRepresentation (firstFiberPotential c z) (f z) +
      (Real.exp (-m.logConformalFactor z) / 2) • (derivAlongReal (logFirstFiberWarp m) z • imaginaryUnitAction 0 (f z) - derivAlongImag (logFirstFiberWarp m) z • imaginaryUnitAction 2 (f z)) ∧
    spinorCovariantDeriv m c f z 3 = infinitesimalRepresentation (secondFiberPotential c z) (f z) +
      (Real.exp (-m.logConformalFactor z) / 2) • (derivAlongImag (logSecondFiberWarp m) z • imaginaryUnitAction 0 (f z) + derivAlongReal (logSecondFiberWarp m) z • imaginaryUnitAction 2 (f z)))

def LinearizationCoordFormulas : Prop := ∀ (m : WarpedMetric) (U : Set ℂ), WarpedMetric.IsSmoothPositiveOn m U →
  (∀ (t : GaugeFactor 2 2 → ℝ) (c v : ℂ → FieldSpace), ∀ z ∈ U, DifferentiableAt ℝ c z →
  DifferentiableAt ℝ v z →
  fieldEquations t m (c + v) z = fieldEquations t m c z + linearizedEquations t m c v z + quadraticPart t (v z) ∧
  (WithLp.toLp 2 (WithLp.toLp 2 (gaugeFixingCondition t m c v z, (linearizedEquations t m c v z).fst), (linearizedEquations t m c v z).snd) : DeformationTarget) =
    deformationFirstOrderPart m c v z + deformationMassPart t (spinorField c z) (v z) ∧
  Real.exp (2 * m.logConformalFactor z) • (deformationFirstOrderPart m c v z).fst.fst = -(adjointCovDerivRe m c (potentialRe m v) z + adjointCovDerivIm m c (potentialIm m v) z +
    (derivAlongReal (logFirstFiberWarp m) z + derivAlongReal (logSecondFiberWarp m) z) • potentialRe m v z + (derivAlongImag (logFirstFiberWarp m) z + derivAlongImag (logSecondFiberWarp m) z) • potentialIm m v z) -
    Real.exp (2 * m.logConformalFactor z) • (InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c z) (firstFiberPotential v z) + InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (secondFiberPotential v z)) ∧
  Real.exp (2 * m.logConformalFactor z) • (deformationFirstOrderPart m c v z).fst.snd 1 = adjointCovDerivRe m c (potentialIm m v) z - adjointCovDerivIm m c (potentialRe m v) z +
    Real.exp (2 * m.logConformalFactor z) • (InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (firstFiberPotential v z) - InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c z) (secondFiberPotential v z)) ∧
  Real.exp (m.logConformalFactor z) • (deformationFirstOrderPart m c v z).fst.snd 0 = adjointCovDerivRe m c (firstFiberPotential v) z + derivAlongReal (logFirstFiberWarp m) z • firstFiberPotential v z + adjointCovDerivIm m c (secondFiberPotential v) z +
    derivAlongImag (logSecondFiberWarp m) z • secondFiberPotential v z - InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c z) (potentialRe m v z) - InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (potentialIm m v z) ∧
  Real.exp (m.logConformalFactor z) • (deformationFirstOrderPart m c v z).fst.snd 2 = adjointCovDerivRe m c (secondFiberPotential v) z + derivAlongReal (logSecondFiberWarp m) z • secondFiberPotential v z - adjointCovDerivIm m c (firstFiberPotential v) z -
    derivAlongImag (logFirstFiberWarp m) z • firstFiberPotential v z - InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (potentialRe m v z) + InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c z) (potentialIm m v z) ∧
  Real.exp (m.logConformalFactor z) • (deformationFirstOrderPart m c v z).snd = scaledChiralOperator m c (spinorField v) z ∧
  ∀ ξ : ℂ → GaugeAlgebra, DifferentiableAt ℝ ξ z → planarInfinitesimalGaugeAction m c ξ z = WithLp.toLp 2 (WithLp.toLp 2
    ![-(Real.exp (-m.logConformalFactor z) • adjointCovDerivRe m c ξ z), -InfinitesimalGaugeAlgebra.bracket (firstFiberPotential c z) (ξ z), -(Real.exp (-m.logConformalFactor z) • adjointCovDerivIm m c ξ z),
      -InfinitesimalGaugeAlgebra.bracket (secondFiberPotential c z) (ξ z)], infinitesimalRepresentation (ξ z) (spinorField c z)))

def GaugeActionCoordFormulas : Prop := ∀ (m : WarpedMetric) (U : Set ℂ), WarpedMetric.IsSmoothPositiveOn m U →
  (∀ (g : ℂ → GaugeAmbientAlgebra 2 2), IsSmoothUnitaryGauge U g → ∀ c : ℂ → FieldSpace, ContDiffOn ℝ ∞ c U →
  ContDiffOn ℝ ∞ (planarGaugeAction m g c) U ∧ (∀ h, IsSmoothUnitaryGauge U h → ∀ z ∈ U, planarGaugeAction m (g * h) c z = planarGaugeAction m g (planarGaugeAction m h c) z) ∧
  (∀ z ∈ U, planarGaugeAction m 1 c z = c z) ∧ ∀ z ∈ U,
  potentialRe m (planarGaugeAction m g c) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (potentialRe m c z) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongReal g z * star (g z)) ∧
  potentialIm m (planarGaugeAction m g c) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (potentialIm m c z) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongImag g z * star (g z)) ∧
  firstFiberPotential (planarGaugeAction m g c) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (firstFiberPotential c z) ∧ secondFiberPotential (planarGaugeAction m g c) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (secondFiberPotential c z) ∧
  spinorField (planarGaugeAction m g c) z = bifundamentalDoubletFirstRep.groupAction (g z) (spinorField c z) ∧ curvatureReIm m (planarGaugeAction m g c) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (curvatureReIm m c z) ∧
  InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongReal g z * star (g z))) = derivAlongReal g z * star (g z) ∧
  InfinitesimalGaugeAlgebra.toGaugeAlgebra (InfinitesimalGaugeAlgebra.ofGaugeAlgebra (derivAlongImag g z * star (g z))) = derivAlongImag g z * star (g z) ∧
  (∀ t, fieldEquations t m (planarGaugeAction m g c) z = equationSymmetryAction (1, 1, g z) (fieldEquations t m c z)) ∧
  (∀ t₀ t', planarDefectDensity t₀ t' m (planarGaugeAction m g c) z = planarDefectDensity t₀ t' m c z) ∧
  (∀ t, sumOfSquaresCurrentRe t m (planarGaugeAction m g c) z = sumOfSquaresCurrentRe t m c z ∧ sumOfSquaresCurrentIm t m (planarGaugeAction m g c) z = sumOfSquaresCurrentIm t m c z) ∧
  (∀ (e : ℂ → BoundedPolynomialMap) t, (e z).IsEquivariant → perturbedEquations t m e (planarGaugeAction m g c) z = equationSymmetryAction (1, 1, g z) (perturbedEquations t m e c z)) ∧
  ∀ v : ℂ → FieldSpace, ContDiffOn ℝ ∞ v U → ∀ (t : GaugeFactor 2 2 → ℝ) (e : ℂ → BoundedPolynomialMap), (e z).IsEquivariant →
    perturbedLinearization t m e (planarGaugeAction m g c) (fun y => fieldSymmetryAction (1, 1, g y) (v y)) z = equationSymmetryAction (1, 1, g z) (perturbedLinearization t m e c v z) ∧
    gaugeFixingCondition t m (planarGaugeAction m g c) (fun y => fieldSymmetryAction (1, 1, g y) (v y)) z = InfinitesimalGaugeAlgebra.adjointAction (g z) (gaugeFixingCondition t m c v z))
end MonopoleEquations
