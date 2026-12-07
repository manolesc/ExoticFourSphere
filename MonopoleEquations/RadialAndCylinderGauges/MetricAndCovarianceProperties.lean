import MonopoleEquations.RadialAndCylinderGauges.CovariantDerivativeComponents
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations

def FrameChangeActionProperties : Prop :=
  (∀ k k' : SpinGaugeMonoid 2 2, k ∈ unitary (SpinGaugeMonoid 2 2) → k' ∈ unitary (SpinGaugeMonoid 2 2) →
    (∀ v, fieldSymmetryAction (k * k') v = fieldSymmetryAction k (fieldSymmetryAction k' v)) ∧ (∀ y, equationSymmetryAction (k * k') y = equationSymmetryAction k (equationSymmetryAction k' y)) ∧
    (∀ e : BoundedPolynomialMap, e.conjugate (k * k') = (e.conjugate k').conjugate k) ∧ (∀ v, ‖fieldSymmetryAction k v‖ = ‖v‖) ∧ (∀ y, ‖equationSymmetryAction k y‖ = ‖y‖) ∧
    (∀ (e : BoundedPolynomialMap) v, (e.conjugate k).eval (bifundamentalDoubletFirstRep.positiveAction k v) = equationSymmetryAction k (e.eval v)) ∧
    (∀ e : BoundedPolynomialMap, e.IsEquivariant → (e.conjugate k).IsEquivariant ∧ e.conjugate k = e.conjugate (k.1, k.2.1, 1)) ∧
    (∀ t₀ t' y, equationWeightedNormSq (doubletCouplings t₀ t') (equationSymmetryAction k y) = equationWeightedNormSq (doubletCouplings t₀ t') y) ∧ ∀ t₀ t' v, doubletFirstDefect t₀ t' (bifundamentalDoubletFirstRep.positiveAction k v) = doubletFirstDefect t₀ t' v) ∧
  (∀ v, fieldSymmetryAction 1 v = v) ∧ (∀ y, equationSymmetryAction 1 y = y) ∧ (∀ e : BoundedPolynomialMap, e.conjugate 1 = e) ∧
  (∀ α h, h ∈ unitary (GaugeAmbientAlgebra 2 2) → rotationLift α h ∈ unitary (SpinGaugeMonoid 2 2)) ∧
  (∀ α β h h', rotationLift (α + β) (h * h') = rotationLift α h * rotationLift β h') ∧ negationLift = rotationLift (-Real.pi) imaginaryUnitGauge ∧
  reflectionLift ∈ unitary (SpinGaugeMonoid 2 2) ∧ imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ (∀ y θ, torusExp y θ ∈ unitary (GaugeAmbientAlgebra 2 2)) ∧
  (∀ y θ θ', torusExp y (θ + θ') = torusExp y θ * torusExp y θ') ∧ (∀ y θ, torusExp y θ * imaginaryUnitGauge = imaginaryUnitGauge * torusExp y θ) ∧
  (∀ y θ, HasDerivAt (torusExp y) (InfinitesimalGaugeAlgebra.toGaugeAlgebra (torusVector y) * torusExp y θ) θ) ∧
  (∀ v, fieldSymmetryAction negationLift (fieldSymmetryAction negationLift v) = v) ∧ (∀ y, equationSymmetryAction negationLift (equationSymmetryAction negationLift y) = y) ∧ (∀ v, fieldSymmetryAction reflectionLift (fieldSymmetryAction reflectionLift v) = v) ∧
  (∀ v, fieldSymmetryAction reflectionLift (fieldSymmetryAction negationLift v) = fieldSymmetryAction negationLift (fieldSymmetryAction reflectionLift v)) ∧
  bifundamentalDoubletFirstRep.positiveAction negationLift basePointSpinor = basePointSpinor ∧ bifundamentalDoubletFirstRep.positiveAction reflectionLift basePointSpinor = basePointSpinor ∧ InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge diagonalBasisSum = -diagonalBasisSum ∧ (∀ y, InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (torusVector y) = torusVector y) ∧
  (∀ y, InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2 (torusVector y) = torusVector ![-y 0, -y 1, y 2, y 3]) ∧ InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2 diagonalBasisSum = diagonalBasisSum ∧
  (∀ (α : ℝ) h (v : FieldSpace), (fieldSymmetryAction (rotationLift α h) v).fst 0 = InfinitesimalGaugeAlgebra.adjointAction h (Real.cos α • v.fst 0 + Real.sin α • v.fst 2) ∧
    (fieldSymmetryAction (rotationLift α h) v).fst 2 = InfinitesimalGaugeAlgebra.adjointAction h (-Real.sin α • v.fst 0 + Real.cos α • v.fst 2) ∧
    (fieldSymmetryAction (rotationLift α h) v).fst 1 = InfinitesimalGaugeAlgebra.adjointAction h (v.fst 1) ∧ (fieldSymmetryAction (rotationLift α h) v).fst 3 = InfinitesimalGaugeAlgebra.adjointAction h (v.fst 3)) ∧
  (∀ (v : FieldSpace) i, (fieldSymmetryAction reflectionLift v).fst i = (![-1, -1, 1, 1] i : ℝ) • InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2 (v.fst i)) ∧
  (∃ L : BoundedPolynomialMap →L[ℝ] MatterSpace → EquationSpace, ∀ e v, L e v = e.eval v) ∧ ContDiff ℝ ∞ (fun p : BoundedPolynomialMap × MatterSpace => p.1.eval p.2) ∧
  ContDiff ℝ ∞ (fun p : SpinGaugeMonoid 2 2 × BoundedPolynomialMap => p.2.conjugate p.1) ∧ ContDiff ℝ ∞ (fieldSymmetryAction : SpinGaugeMonoid 2 2 → _) ∧
  ContDiff ℝ ∞ (equationSymmetryAction : SpinGaugeMonoid 2 2 → _)

def InvariantUnderFiberTranslations : Prop := ∀ (m : WarpedMetric) (t : GaugeFactor 2 2 → ℝ) (c v : ℂ → FieldSpace) (f : ℂ → MatterSpace) (x : RealFourSpace),
  bifundamentalDoubletFirstRep.curvatureResidual t m.orthonormalFrame (liftedPotential c) (liftedSpinor c) x = (fieldEquations t m c (planeComplexCoord x)).fst ∧
  bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (liftedSpinor c) x = (fieldEquations t m c (planeComplexCoord x)).snd ∧
  fieldStrength m.orthonormalFrame (liftedPotential c) x = fieldStrength m.orthonormalFrame (liftedPotential c) (complexEmbedding (planeComplexCoord x)) ∧
  covariantDeriv m.orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection m.orthonormalFrame (liftedPotential c)) (fun y => f (planeComplexCoord y)) x = spinorCovariantDeriv m c f (planeComplexCoord x) ∧
  bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (fun y => f (planeComplexCoord y)) x = bifundamentalDoubletFirstRep.chiralOperator m.orthonormalFrame (liftedPotential c) (fun y => f (planeComplexCoord y)) (complexEmbedding (planeComplexCoord x)) ∧
  codiffSelfDualOperator m.orthonormalFrame (adjointConnection (liftedPotential c)) (liftedPotential v) x = codiffSelfDualOperator m.orthonormalFrame (adjointConnection (liftedPotential c)) (liftedPotential v) (complexEmbedding (planeComplexCoord x)) ∧
  (∀ g : ℂ → GaugeAmbientAlgebra 2 2, gaugeTransform m.orthonormalFrame (fun y => g (planeComplexCoord y)) (liftedPotential c) = liftedPotential (planarGaugeAction m g c)) ∧
  m.orthonormalFrame.scalarCurvature x = m.scalarCurvature (planeComplexCoord x)

def SpinorNormSqWeightedDivGradFormula : Prop := ∀ (m : WarpedMetric) (U : Set ℂ), WarpedMetric.IsSmoothPositiveOn m U → ∀ (t₀ t' : ℝ) (c : ℂ → FieldSpace), ContDiffOn ℝ ∞ c U →
  (∀ z ∈ U, fieldEquations (doubletCouplings t₀ t') m c z = 0) → ∀ z ∈ U,
  derivAlongReal (fun y => m.fiberWarpProduct y * derivAlongReal (fun x => ‖spinorField c x‖ ^ 2) y) z + derivAlongImag (fun y => m.fiberWarpProduct y * derivAlongImag (fun x => ‖spinorField c x‖ ^ 2) y) z =
    2 * m.volumeDensity z * (‖spinorCovariantDeriv m c (spinorField c) z‖ ^ 2 + m.scalarCurvature z / 4 * ‖spinorField c z‖ ^ 2 + ‖spinorField c z‖ ^ 4 / 3 + doubletFirstDefect t₀ t' (spinorField c z)) ∧
  Real.exp (m.logConformalFactor z) * spinorCurrent (doubletCouplings t₀ t') m c 0 z = -derivAlongReal (fun x => ‖spinorField c x‖ ^ 2) z / 2 ∧
  Real.exp (m.logConformalFactor z) * spinorCurrent (doubletCouplings t₀ t') m c 2 z = -derivAlongImag (fun x => ‖spinorField c x‖ ^ 2) z / 2

def PointwiseSumOfSquaresIdentity : Prop := ∀ (m : WarpedMetric) (U : Set ℂ), WarpedMetric.IsSmoothPositiveOn m U → ∀ (t₀ t' : ℝ) (c : ℂ → FieldSpace), 0 < t₀ → 0 < t' → ContDiffOn ℝ ∞ c U →
  ContDiffOn ℝ ∞ (sumOfSquaresCurrentRe (doubletCouplings t₀ t') m c) U ∧ ContDiffOn ℝ ∞ (sumOfSquaresCurrentIm (doubletCouplings t₀ t') m c) U ∧
  ContDiffOn ℝ ∞ (planarDefectDensity t₀ t' m c) U ∧ ∀ z ∈ U,
  equationWeightedNormSq (doubletCouplings t₀ t') (fieldEquations (doubletCouplings t₀ t') m c z) * m.volumeDensity z = planarDefectDensity t₀ t' m c z * m.volumeDensity z - 3 / 16 * m.scalarCurvature z ^ 2 * m.volumeDensity z +
    derivAlongReal (sumOfSquaresCurrentRe (doubletCouplings t₀ t') m c) z + derivAlongImag (sumOfSquaresCurrentIm (doubletCouplings t₀ t') m c) z

def LinearizedCrossTermAndMassBound : Prop := (∀ t₀ t' : ℝ, 0 < t₀ → 0 < t' → ∃ C : ℝ, ∀ (m : WarpedMetric) (U : Set ℂ), WarpedMetric.IsSmoothPositiveOn m U →
    ∀ c v : ℂ → FieldSpace, ContDiffOn ℝ ∞ c U →
    ContDiffOn ℝ ∞ v U → ∀ z ∈ U,
    |2 * deformationWeightedInner (doubletCouplings t₀ t') (deformationFirstOrderPart m c v z) (deformationMassPart (doubletCouplings t₀ t') (spinorField c z) (v z)) * m.volumeDensity z -
      4 * (derivAlongReal (fun y => m.fiberWarpProduct y * Real.exp (m.logConformalFactor y) * linearizedSpinorCurrent c v 0 y) z + derivAlongImag (fun y => m.fiberWarpProduct y * Real.exp (m.logConformalFactor y) * linearizedSpinorCurrent c v 2 y) z)|
      ≤ C * ‖spinorCovariantDeriv m c (spinorField c) z‖ * ‖v z‖ ^ 2 * m.volumeDensity z) ∧
  ∀ t₀ t' : ℝ, 0 < t₀ → 0 < t' → ∃ δ > 0, ∃ μ > 0, ∀ Φ, NearBasePointOrbit δ Φ → ∀ v : FieldSpace,
    μ * ‖v‖ ^ 2 ≤ deformationWeightedInner (doubletCouplings t₀ t') (deformationMassPart (doubletCouplings t₀ t') Φ v) (deformationMassPart (doubletCouplings t₀ t') Φ v)

def ConformalCoordChangeCovariance : Prop := ∀ (U : Set ℂ) (m : WarpedMetric) (U' : Set ℂ) (m' : WarpedMetric) (ψ : ℂ → ℂ) (α : ℂ → ℝ), ConformalCoordChange U m U' m' ψ α →
  ∀ h ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ c : ℂ → FieldSpace, ContDiffOn ℝ ∞ c U' →
  ContDiffOn ℝ ∞ (fieldPullback ψ (fun z => rotationLift (α z) h) c) U ∧ ∀ z ∈ U,
  m.volumeDensity z = m'.volumeDensity (ψ z) * ‖deriv ψ z‖ ^ 2 ∧ m.scalarCurvature z = m'.scalarCurvature (ψ z) ∧
  (∀ t₀ t', fieldEquations (doubletCouplings t₀ t') m (fieldPullback ψ (fun z => rotationLift (α z) h) c) z = equationSymmetryAction (rotationLift (α z) h) (fieldEquations (doubletCouplings t₀ t') m' c (ψ z)) ∧
    planarDefectDensity t₀ t' m (fieldPullback ψ (fun z => rotationLift (α z) h) c) z = planarDefectDensity t₀ t' m' c (ψ z)) ∧
  (∀ g, IsSmoothUnitaryGauge U' g → planarGaugeAction m (fun y => h * g (ψ y) * star h) (fieldPullback ψ (fun z => rotationLift (α z) h) c) z =
    fieldPullback ψ (fun z => rotationLift (α z) h) (planarGaugeAction m' g c) z) ∧
  ∀ v : ℂ → FieldSpace, ContDiffOn ℝ ∞ v U' → ∀ t₀ t',
    linearizedEquations (doubletCouplings t₀ t') m (fieldPullback ψ (fun z => rotationLift (α z) h) c) (fieldPullback ψ (fun z => rotationLift (α z) h) v) z =
      equationSymmetryAction (rotationLift (α z) h) (linearizedEquations (doubletCouplings t₀ t') m' c v (ψ z)) ∧
    gaugeFixingCondition (doubletCouplings t₀ t') m (fieldPullback ψ (fun z => rotationLift (α z) h) c) (fieldPullback ψ (fun z => rotationLift (α z) h) v) z =
      InfinitesimalGaugeAlgebra.adjointAction h (gaugeFixingCondition (doubletCouplings t₀ t') m' c v (ψ z))

def ReflectionCovariance : Prop := ∀ (m : WarpedMetric) (U : Set ℂ), WarpedMetric.IsSmoothPositiveOn m U → (∀ z ∈ U, negConj z ∈ U) →
  (∀ z ∈ U, m.logConformalFactor (negConj z) = m.logConformalFactor z ∧ m.firstFiberWarp (negConj z) = m.firstFiberWarp z ∧ m.secondFiberWarp (negConj z) = m.secondFiberWarp z) →
  ∀ c : ℂ → FieldSpace, ContDiffOn ℝ ∞ c U → ContDiffOn ℝ ∞ (fieldPullback negConj (fun _ => reflectionLift) c) U ∧ ∀ z ∈ U,
  (∀ t₀ t', fieldEquations (doubletCouplings t₀ t') m (fieldPullback negConj (fun _ => reflectionLift) c) z = equationSymmetryAction reflectionLift (fieldEquations (doubletCouplings t₀ t') m c (negConj z))) ∧
  (∀ g, IsSmoothUnitaryGauge U g → planarGaugeAction m (fun y => reflectionLift.2.2 * g (negConj y) * star reflectionLift.2.2) (fieldPullback negConj (fun _ => reflectionLift) c) z =
    fieldPullback negConj (fun _ => reflectionLift) (planarGaugeAction m g c) z) ∧
  ∀ v : ℂ → FieldSpace, ContDiffOn ℝ ∞ v U → ∀ t₀ t',
    linearizedEquations (doubletCouplings t₀ t') m (fieldPullback negConj (fun _ => reflectionLift) c) (fieldPullback negConj (fun _ => reflectionLift) v) z =
      equationSymmetryAction reflectionLift (linearizedEquations (doubletCouplings t₀ t') m c v (negConj z)) ∧
    gaugeFixingCondition (doubletCouplings t₀ t') m (fieldPullback negConj (fun _ => reflectionLift) c) (fieldPullback negConj (fun _ => reflectionLift) v) z =
      InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2 (gaugeFixingCondition (doubletCouplings t₀ t') m c v (negConj z))

def hyperbolicPlaneProductMetric : WarpedMetric := ⟨fun _ => 0, fun z => Real.cosh z.re, fun z => Real.cosh z.im⟩

def InterpolatedMetricFamilyProperties : Prop := ContDiff ℝ ∞ radialCutoff ∧ (∀ z, 0 ≤ radialCutoff z ∧ radialCutoff z ≤ 1 ∧ (‖z‖ ≤ 1 / 2 → radialCutoff z = 1) ∧
    (1 ≤ ‖z‖ → radialCutoff z = 0) ∧ radialCutoff (-z) = radialCutoff z ∧ radialCutoff (negConj z) = radialCutoff z) ∧
  hyperbolicPlaneProductMetric.IsSmoothPositiveOn Set.univ ∧ warpedMetric 1 = hyperbolicPlaneProductMetric ∧ (∀ z, hyperbolicPlaneProductMetric.scalarCurvature z = -4 ∧ hyperbolicPlaneProductMetric.volumeDensity z = coshWeight z ∧ hyperbolicPlaneProductMetric.fiberWarpProduct z = coshWeight z) ∧
  (∀ τ ∈ Set.Icc (0 : ℝ) 1, (warpedMetric τ).IsSmoothPositiveOn puncturedPlane ∧ ContDiff ℝ ∞ (warpedMetric τ).firstFiberWarp ∧ ContDiff ℝ ∞ (warpedMetric τ).secondFiberWarp ∧
    ConformalCoordChange puncturedPlane (warpedMetric τ) puncturedPlane (warpedMetric τ) (fun z => -z) (fun _ => -Real.pi) ∧ ∀ z,
    (1 ≤ ‖z‖ → (warpedMetric τ).logConformalFactor z = 0 ∧ (warpedMetric τ).firstFiberWarp z = Real.cosh z.re ∧ (warpedMetric τ).secondFiberWarp z = Real.cosh z.im) ∧
    (1 < ‖z‖ → (warpedMetric τ).scalarCurvature z = -4) ∧
    (z ≠ 0 → ‖z‖ ≤ 1 / 2 → Real.exp ((warpedMetric τ).logConformalFactor z) = ‖z‖ ^ (coneExponent τ - 1)) ∧
    (‖z‖ ≤ 1 / 2 → (warpedMetric τ).firstFiberWarp z = 1 + τ * (Real.cosh z.re - 1) ∧ (warpedMetric τ).secondFiberWarp z = 1 + τ * (Real.cosh z.im - 1)) ∧
    1 ≤ (warpedMetric τ).firstFiberWarp z ∧ 1 ≤ (warpedMetric τ).secondFiberWarp z ∧ (warpedMetric τ).fiberWarpProduct z ≤ coshWeight z ∧ 0 ≤ (warpedMetric τ).logConformalFactor z ∧
    (warpedMetric τ).logConformalFactor (negConj z) = (warpedMetric τ).logConformalFactor z ∧ (warpedMetric τ).firstFiberWarp (negConj z) = (warpedMetric τ).firstFiberWarp z ∧ (warpedMetric τ).secondFiberWarp (negConj z) = (warpedMetric τ).secondFiberWarp z) ∧
  (∃ S : ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ puncturedPlane, |(warpedMetric τ).scalarCurvature z| ≤ S ∧ coshWeight z ≤ S * (warpedMetric τ).fiberWarpProduct z) ∧
  (∀ j, ∃ C, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ, iteratedFDerivNorm j (derivAlongReal (logFirstFiberWarp (warpedMetric τ))) z ≤ C ∧ iteratedFDerivNorm j (derivAlongImag (logFirstFiberWarp (warpedMetric τ))) z ≤ C ∧
    iteratedFDerivNorm j (derivAlongReal (logSecondFiberWarp (warpedMetric τ))) z ≤ C ∧ iteratedFDerivNorm j (derivAlongImag (logSecondFiberWarp (warpedMetric τ))) z ≤ C ∧
    (1 / 8 ≤ ‖z‖ → iteratedFDerivNorm j (warpedMetric τ).logConformalFactor z ≤ C) ∧
    (‖z‖ ≤ 1 → |derivAlongReal (logFirstFiberWarp (warpedMetric τ)) z| + |derivAlongImag (logFirstFiberWarp (warpedMetric τ)) z| + |derivAlongReal (logSecondFiberWarp (warpedMetric τ)) z| + |derivAlongImag (logSecondFiberWarp (warpedMetric τ)) z| ≤ C * ‖z‖)) ∧
  ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => ((warpedMetric p.1).logConformalFactor p.2, (warpedMetric p.1).firstFiberWarp p.2, (warpedMetric p.1).secondFiberWarp p.2)) (Set.univ ×ˢ puncturedPlane)

def SeedReferenceProperties : Prop := ContDiff ℝ ∞ hyperbolicProductSeed ∧ (∀ j, ∃ C, ∀ z, iteratedFDerivNorm j hyperbolicProductSeed z ≤ C) ∧ ‖basePointSpinor‖ ^ 2 = 3 ∧
  (∀ z, hyperbolicProductSeed z = fieldSymmetryAction negationLift (hyperbolicProductSeed (-z)) ∧ hyperbolicProductSeed z = fieldSymmetryAction reflectionLift (hyperbolicProductSeed (negConj z))) ∧
  (∀ t₀ t' z, fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric hyperbolicProductSeed z = 0 ∧ planarDefectDensity t₀ t' hyperbolicPlaneProductMetric hyperbolicProductSeed z = 0 ∧ spinorCovariantDeriv hyperbolicPlaneProductMetric hyperbolicProductSeed (spinorField hyperbolicProductSeed) z = 0 ∧
    antiSelfDualFieldStrength hyperbolicPlaneProductMetric.orthonormalFrame (liftedPotential hyperbolicProductSeed) (complexEmbedding z) = 0 ∧
    sumOfSquaresCurrentRe (doubletCouplings t₀ t') hyperbolicPlaneProductMetric hyperbolicProductSeed z = 3 * Real.sinh z.re * Real.cosh z.im ∧ sumOfSquaresCurrentIm (doubletCouplings t₀ t') hyperbolicPlaneProductMetric hyperbolicProductSeed z = 0) ∧
  (∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y, ContDiffOn ℝ ∞ (referenceConfiguration τ y) puncturedPlane ∧ (∀ z, 1 ≤ ‖z‖ → referenceConfiguration τ y z = hyperbolicProductSeed z) ∧ ∀ z ∈ puncturedPlane,
    referenceConfiguration τ y z = fieldSymmetryAction negationLift (referenceConfiguration τ y (-z)) ∧
    referenceConfiguration τ ![y 0, y 1, -y 2, -y 3] z = fieldSymmetryAction reflectionLift (referenceConfiguration τ y (negConj z)) ∧
    potentialRe (warpedMetric τ) (referenceConfiguration τ y) z = (radialCutoff z * z.im / ‖z‖ ^ 2) • torusVector y ∧
    potentialIm (warpedMetric τ) (referenceConfiguration τ y) z = -(radialCutoff z * z.re / ‖z‖ ^ 2) • torusVector y ∧
    firstFiberPotential (referenceConfiguration τ y) z = ((1 - radialCutoff z) * Real.tanh z.re / 2) • diagonalBasisSum ∧
    secondFiberPotential (referenceConfiguration τ y) z = ((1 - radialCutoff z) * Real.tanh z.im / 2) • diagonalBasisSum ∧ spinorField (referenceConfiguration τ y) z = (1 - radialCutoff z) • basePointSpinor) ∧
  ∀ (m m' : WarpedMetric) (c c' : ℂ → FieldSpace) (z : ℂ), (∀ᶠ x in 𝓝 z, m.logConformalFactor x = m'.logConformalFactor x ∧ m.firstFiberWarp x = m'.firstFiberWarp x ∧ m.secondFiberWarp x = m'.secondFiberWarp x ∧
    c x = c' x) → (∀ t, fieldEquations t m c z = fieldEquations t m' c' z ∧ sumOfSquaresCurrentRe t m c z = sumOfSquaresCurrentRe t m' c' z ∧ sumOfSquaresCurrentIm t m c z = sumOfSquaresCurrentIm t m' c' z) ∧
    (∀ t₀ t', planarDefectDensity t₀ t' m c z = planarDefectDensity t₀ t' m' c' z) ∧ m.scalarCurvature z = m'.scalarCurvature z ∧
    ∀ (t : GaugeFactor 2 2 → ℝ) (v v' : ℂ → FieldSpace), (∀ᶠ x in 𝓝 z, v x = v' x) →
      linearizedEquations t m c v z = linearizedEquations t m' c' v' z ∧ gaugeFixingCondition t m c v z = gaugeFixingCondition t m' c' v' z

def BranchedCoverMetricProperties : Prop := branchedCoverMetric.IsSmoothPositiveOn Set.univ ∧
  (∀ u : ℂ, ‖threeHalvesPow u‖ = ‖u‖ ^ (3 / 2 : ℝ) ∧ threeHalvesPow u ^ 2 = u ^ 3 ∧
    (‖threeHalvesPow u‖ ≤ 1 / 2 → branchedCoverMetric.logConformalFactor u = Real.log (3 / 2) ∧ branchedCoverMetric.firstFiberWarp u = 1 ∧ branchedCoverMetric.secondFiberWarp u = 1)) ∧
  ConformalCoordChange Set.univ branchedCoverMetric Set.univ branchedCoverMetric (fun u => cubeRootOfUnity * u) (fun _ => 2 * Real.pi / 3) ∧
  ∀ β : ℝ, ConformalCoordChange {u | u * Complex.exp (-β * Complex.I) ∈ Complex.slitPlane} branchedCoverMetric puncturedPlane (warpedMetric 0)
    (fun u => Complex.exp (3 / 2 * β * Complex.I) * threeHalvesPow (u * Complex.exp (-β * Complex.I)))
    (fun u => (β + Complex.arg (u * Complex.exp (-β * Complex.I))) / 2)

end MonopoleEquations
