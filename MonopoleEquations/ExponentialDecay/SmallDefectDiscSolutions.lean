import MonopoleEquations.ExponentialDecay.HalfCylinderSolutions
import MonopoleEquations.BubblingCompactness.PerturbedSolutionStatements
import MonopoleEquations.BubblingCompactness.JetDensityInequalities
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PlanarFieldEquations

def divWeightedGrad (N f : ℂ → ℝ) (z : ℂ) : ℝ := derivAlongReal (fun x => N x * derivAlongReal f x) z + derivAlongImag (fun x => N x * derivAlongImag f x) z

def excessDensity (τ : ℝ) (z : ℂ) : ℝ := 3 / 16 * (warpedMetric τ).scalarCurvature z ^ 2 * (warpedMetric τ).volumeDensity z - 3 * coshWeight z

def defectVolumeDensity (t₀ t' τ : ℝ) (c : ℂ → FieldSpace) (z : ℂ) : ℝ := planarDefectDensity t₀ t' (warpedMetric τ) c z * (warpedMetric τ).volumeDensity z

def normalizedHyperbolicProductMetric (z₀ : ℂ) : WarpedMetric :=
  ⟨fun _ => 0, fun z => Real.cosh z.re / Real.cosh z₀.re, fun z => Real.cosh z.im / Real.cosh z₀.im⟩

def localConfigurationOnDisc (z₀ : ℂ) (c : ℂ → FieldSpace) : LocalConfiguration 2 2 MatterSpace := ⟨planeComplexCoord ⁻¹' ball z₀ 5, (normalizedHyperbolicProductMetric z₀).orthonormalFrame, liftedPotential c, liftedSpinor c⟩

structure SmallDefectDiscSolution (t₀ t' U₀ b : ℝ) (z₀ : ℂ) (c : ℂ → FieldSpace) (e : ℂ → BoundedPolynomialMap) : Prop where
  contDiffOn_field : ContDiffOn ℝ ∞ c (ball z₀ 5)
  contDiffOn_perturbation : ContDiffOn ℝ ∞ e (ball z₀ 5)
  isEquivariant : ∀ z ∈ ball z₀ 5, (e z).IsEquivariant
  iteratedFDerivBoundedOn_perturbation : IteratedFDerivBoundedOn 6 b e (ball z₀ 5)
  perturbedEquations_eq_zero_and_norm_le : ∀ z ∈ ball z₀ 5, perturbedEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric e c z = 0 ∧ ‖spinorField c z‖ ≤ U₀
  integrableOn_defectDensity : IntegrableOn (planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c) (ball z₀ 5)
  integral_defectDensity_le : ∫ z in ball z₀ 5, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z ≤ b

structure APrioriBounds (t₀ t' τ M : ℝ) (c : ℂ → FieldSpace) : Prop where
  norm_spinorField_and_potentials_le : ∀ z ∈ puncturedPlane, ‖spinorField c z‖ ≤ M ∧ ‖firstFiberPotential c z‖ ≤ M ∧ ‖secondFiberPotential c z‖ ≤ M
  integrableOn_defectVolumeDensity : IntegrableOn (defectVolumeDensity t₀ t' τ c) puncturedPlane
  integral_defectVolumeDensity_le : ∫ z in puncturedPlane, defectVolumeDensity t₀ t' τ c z ≤ M
end PlanarFieldEquations
open PlanarFieldEquations

def PuncturedDiscMaximumPrinciple : Prop := ∀ Λ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ (N f : ℂ → ℝ) (M B K : ℝ), 0 ≤ K →
  ContDiffOn ℝ 1 N (puncturedPlane ∩ ball 0 (R + 1)) → ContDiffOn ℝ 2 f (puncturedPlane ∩ ball 0 (R + 1)) →
  (∀ z ∈ puncturedPlane ∩ ball 0 (R + 1), 1 ≤ Λ * N z ∧ |derivAlongReal N z| + |derivAlongImag N z| ≤ Λ * ‖z‖) →
  (∃ S, ∀ z ∈ puncturedPlane, ‖z‖ ≤ R → f z ≤ S) → (∀ z : ℂ, ‖z‖ = R → f z ≤ B) →
  (∀ z ∈ puncturedPlane, ‖z‖ < R → M < f z → -K ≤ divWeightedGrad N f z) → ∀ z ∈ puncturedPlane, ‖z‖ ≤ R → f z ≤ max M B + C * K

def WeightedSolutionUniformBound : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → (∃ U₀, ∀ τ y R₁ (e : ℂ → BoundedPolynomialMap) c, AdmissibleExponentsAt τ y → 2 ≤ R₁ →
    (∀ z : ℂ, ‖z‖ ≤ R₁ → e z = 0) →
    BoundedWeightedSolution t₀ t' τ y R₁ e c → ∀ z ∈ puncturedPlane, ‖spinorField c z‖ ≤ U₀) ∧
  ∀ τ y c, AdmissibleExponentsAt τ y → WeightedSolution t₀ t' τ y 0 c → ∀ R, ∃ R₁ ≥ R, BoundedWeightedSolution t₀ t' τ y R₁ 0 c

def FiberPotentialSubsolution : Prop := ∀ (m : WarpedMetric) (U : Set ℂ), m.IsSmoothPositiveOn U → ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' →
  ∀ c : ℂ → FieldSpace, ContDiffOn ℝ ∞ c U →
  (∀ z ∈ U, fieldEquations (doubletCouplings t₀ t') m c z = 0) → ∀ z ∈ U,
  -(m.secondFiberWarp z / m.firstFiberWarp z * (derivAlongReal m.firstFiberWarp z ^ 2 + derivAlongImag m.firstFiberWarp z ^ 2) * ‖spinorField c z‖ ^ 2) ≤
    divWeightedGrad (fun x => m.secondFiberWarp x / m.firstFiberWarp x) (fun x => couplingWeightedInner (doubletCouplings t₀ t') (weightedFirstFiberPotential m c x) (weightedFirstFiberPotential m c x)) z ∧
  -(m.firstFiberWarp z / m.secondFiberWarp z * (derivAlongReal m.secondFiberWarp z ^ 2 + derivAlongImag m.secondFiberWarp z ^ 2) * ‖spinorField c z‖ ^ 2) ≤
    divWeightedGrad (fun x => m.firstFiberWarp x / m.secondFiberWarp x) (fun x => couplingWeightedInner (doubletCouplings t₀ t') (weightedSecondFiberPotential m c x) (weightedSecondFiberPotential m c x)) z

def InteriorPotentialBound : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∀ M R : ℝ, 2 ≤ R → ∃ M', ∀ τ y c, AdmissibleExponentsAt τ y → WeightedConfiguration τ y c →
  (∀ z ∈ puncturedPlane, ‖z‖ < R + 1 → fieldEquations (doubletCouplings t₀ t') (warpedMetric τ) c z = 0 ∧ ‖spinorField c z‖ ≤ M) →
  (∀ z : ℂ, ‖z‖ = R → ‖firstFiberPotential c z‖ ≤ M ∧ ‖secondFiberPotential c z‖ ≤ M) → ∀ z ∈ puncturedPlane, ‖z‖ ≤ R → ‖firstFiberPotential c z‖ ≤ M' ∧ ‖secondFiberPotential c z‖ ≤ M'

def ExcessDensityBounds : Prop := excessDensity 1 = 0 ∧ ∃ E, ∀ τ ∈ Set.Icc (0 : ℝ) 1, IntegrableOn (excessDensity τ) puncturedPlane ∧
  (∫ z in puncturedPlane, excessDensity τ z ≤ E) ∧ (∀ z : ℂ, 1 < ‖z‖ → excessDensity τ z = 0) ∧ ContinuousOn (excessDensity τ) puncturedPlane ∧
  IntegrableOn (fun z => Real.exp (2 * (warpedMetric τ).logConformalFactor z) / (warpedMetric τ).fiberWarpProduct z) puncturedPlane ∧
  ∫ z in puncturedPlane, Real.exp (2 * (warpedMetric τ).logConformalFactor z) / (warpedMetric τ).fiberWarpProduct z ≤ E

def CutoffSeedEquationEstimate : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∃ C : ℝ, 0 < C ∧
  (∀ y : EquationSpace, 0 ≤ equationWeightedNormSq (doubletCouplings t₀ t') y ∧ equationWeightedNormSq (doubletCouplings t₀ t') y ≤ C * ‖y‖ ^ 2) ∧
  (∀ (m : WarpedMetric) c z, 0 ≤ planarDefectDensity t₀ t' m c z) ∧
  ∀ (c : ℂ → FieldSpace) (χ : ℂ → ℝ) (z : ℂ), DifferentiableAt ℝ c z → DifferentiableAt ℝ χ z →
    ‖fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric (fun x => hyperbolicProductSeed x + χ x • (c x - hyperbolicProductSeed x)) z - χ z • fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric c z‖ ≤
      C * ((|derivAlongReal χ z| + |derivAlongImag χ z|) * ‖c z - hyperbolicProductSeed z‖ + |χ z ^ 2 - χ z| * ‖c z - hyperbolicProductSeed z‖ ^ 2)

def DefectIdentityForSeedAsymptotic : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ (c : ℂ → FieldSpace) (R C : ℝ), 2 ≤ R →
  ContDiffOn ℝ ∞ c puncturedPlane →
  (∀ z : ℂ, R ≤ ‖z‖ → c z = hyperbolicProductSeed z) → (∀ z ∈ puncturedPlane, ‖z‖ < 2 → fieldEquations (doubletCouplings t₀ t') (warpedMetric τ) c z = 0) →
  (∀ z ∈ puncturedPlane, ‖z‖ ≤ 1 → ‖spinorField c z‖ ≤ C ∧ ‖firstFiberPotential c z‖ ≤ C ∧ ‖secondFiberPotential c z‖ ≤ C ∧
    ‖adjointCovDerivAngular (warpedMetric τ) c (secondFiberPotential c) z‖ ≤ C * ‖z‖ ^ (1 / 3 : ℝ)) →
  IntegrableOn (defectVolumeDensity t₀ t' τ c) puncturedPlane ∧ ∫ z in puncturedPlane, defectVolumeDensity t₀ t' τ c z =
    (∫ z in puncturedPlane, equationWeightedNormSq (doubletCouplings t₀ t') (fieldEquations (doubletCouplings t₀ t') (warpedMetric τ) c z) * (warpedMetric τ).volumeDensity z) + ∫ z in puncturedPlane, excessDensity τ z

def DefectInequality : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∀ (R₁ R₂ : ℝ) (e : ℂ → BoundedPolynomialMap), 2 ≤ R₁ →
  AdmissiblePerturbation R₁ R₂ (-Real.pi) e → ∀ τ y c, AdmissibleExponentsAt τ y →
  WeightedSolution t₀ t' τ y e c → IntegrableOn (defectVolumeDensity t₀ t' τ c) puncturedPlane ∧ ∫ z in puncturedPlane, defectVolumeDensity t₀ t' τ c z ≤
    (∫ z in puncturedPlane, equationWeightedNormSq (doubletCouplings t₀ t') ((e z).eval (spinorField c z)) * (warpedMetric τ).volumeDensity z) + ∫ z in puncturedPlane, excessDensity τ z

def PerturbationCombinationSmallness : Prop := ∀ (R₁ R₂ α : ℝ) (N : ℕ) (e : Fin N → ℂ → BoundedPolynomialMap), (∀ j, AdmissiblePerturbation R₁ R₂ α (e j)) →
  (∀ b > 0, ∀ k, ∃ ε > 0, ∀ l : RealCoordinateSpace N, ‖l‖ < ε → IteratedFDerivBoundedOn k b (linearCombination l e) Set.univ) ∧
  (∀ k, ∃ K, ∀ l : RealCoordinateSpace N, ‖l‖ ≤ 1 → IteratedFDerivBoundedOn k K (linearCombination l e) Set.univ) ∧
  ∀ U₀ : ℝ, ∃ C, ∀ (q : BoundedPolynomialMap) (v : MatterSpace), ‖v‖ ≤ U₀ → ‖q.eval v‖ ≤ C * ‖q‖

def DefectIntegralUniformBound : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∃ E₀, ∀ R₁ ≥ (2 : ℝ), ∀ (R₂ : ℝ) (N : ℕ) (e : Fin N → ℂ → BoundedPolynomialMap),
  (∀ j, AdmissiblePerturbation R₁ R₂ (-Real.pi) (e j)) → ∃ ε > 0, ∀ τ y (l : RealCoordinateSpace N) c, AdmissibleExponentsAt τ y → ‖l‖ < ε →
    BoundedWeightedSolution t₀ t' τ y R₁ (linearCombination l e) c → IntegrableOn (defectVolumeDensity t₀ t' τ c) puncturedPlane ∧ ∫ z in puncturedPlane, defectVolumeDensity t₀ t' τ c z ≤ E₀

def FarDiscJetBounds : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∀ U₀ : ℝ, ∃ T b₀ : ℝ, 0 < b₀ ∧ ∀ b ≤ b₀, ∀ z₀ c e,
  SmallDefectDiscSolution t₀ t' U₀ b z₀ c e →
  (localConfigurationOnDisc z₀ c).IsSmooth ∧ ∀ x, planeComplexCoord x ∈ ball z₀ 4 → (localConfigurationOnDisc z₀ c).FieldJetBound bifundamentalDoubletFirstRep 5 x T

def FarDiscSmallnessOfJetBounds : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∀ U₀ T : ℝ, ∀ η > 0, ∃ b > 0, ∀ z₀ c e,
  SmallDefectDiscSolution t₀ t' U₀ b z₀ c e →
  (localConfigurationOnDisc z₀ c).IsSmooth → (∀ x, planeComplexCoord x ∈ ball z₀ 4 → (localConfigurationOnDisc z₀ c).FieldJetBound bifundamentalDoubletFirstRep 5 x T) →
  ‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z₀‖ ≤ η ∧ doubletFirstDefect t₀ t' (spinorField c z₀) ≤ η ∧ |‖spinorField c z₀‖ ^ 2 - 3| ≤ η ∧ ∀ i j,
    ‖curvature (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) (complexEmbedding z₀) i j (spinorField c z₀)‖ ≤ η

def NormalizedMetricIdentities : Prop := ∀ (z₀ : ℂ), (normalizedHyperbolicProductMetric z₀).IsSmoothPositiveOn Set.univ ∧ ∀ (c : ℂ → FieldSpace) (U : Set ℂ), IsOpen U →
  ContDiffOn ℝ ∞ c U → ∀ z ∈ U, (∀ t, fieldEquations t (normalizedHyperbolicProductMetric z₀) c z = fieldEquations t hyperbolicPlaneProductMetric c z) ∧
  spinorCovariantDeriv (normalizedHyperbolicProductMetric z₀) c (spinorField c) z = spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z ∧
  antiSelfDualFieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (complexEmbedding z) = antiSelfDualFieldStrength hyperbolicPlaneProductMetric.orthonormalFrame (liftedPotential c) (complexEmbedding z) ∧
  (‖infinitesimalRepresentation (firstFiberPotential c z) (spinorField c z)‖ ≤ ‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z‖ + ‖spinorField c z‖ ∧
    ‖infinitesimalRepresentation (secondFiberPotential c z) (spinorField c z)‖ ≤ ‖spinorCovariantDeriv hyperbolicPlaneProductMetric c (spinorField c) z‖ + ‖spinorField c z‖) ∧
  ∀ (k : Fin 3) v, let R := curvature (normalizedHyperbolicProductMetric z₀).orthonormalFrame (bifundamentalDoubletFirstRep.positiveSpinorConnection (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c)) (complexEmbedding z)
    (![R 0 1 v + R 2 3 v, R 0 2 v + R 3 1 v, R 0 3 v + R 1 2 v] k : MatterSpace) =
      (if k = 0 then imaginaryUnitAction 0 v else 0) + infinitesimalRepresentation (selfDualFieldStrength (normalizedHyperbolicProductMetric z₀).orthonormalFrame (liftedPotential c) (complexEmbedding z) k) v

def FarDiscNearOrbitBounds : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∀ U₀ : ℝ, ∃ M, ∀ δ > 0, ∃ b > 0, ∀ z₀ c e,
  SmallDefectDiscSolution t₀ t' U₀ b z₀ c e →
  NearBasePointOrbit δ (spinorField c z₀) ∧ ‖firstFiberPotential c z₀‖ ≤ M ∧ ‖secondFiberPotential c z₀‖ ≤ M

def UniformAPrioriBounds : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∃ M, ∀ δ > 0, ∃ R₀ ≥ (8 : ℝ), ∀ R₁ ≥ R₀, ∀ (R₂ : ℝ) (N : ℕ)
  (e : Fin N → ℂ → BoundedPolynomialMap),
  (∀ j, AdmissiblePerturbation R₁ R₂ (-Real.pi) (e j)) → ∃ ε > 0, ε ≤ 1 ∧ ∀ τ y (l : RealCoordinateSpace N) c, AdmissibleExponentsAt τ y → ‖l‖ < ε →
    BoundedWeightedSolution t₀ t' τ y R₁ (linearCombination l e) c → APrioriBounds t₀ t' τ M c ∧ ∀ z : ℂ, R₀ - 6 ≤ ‖z‖ → NearBasePointOrbit δ (spinorField c z)

def LocalHigherOrderBoundsInGauge : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∀ (j : ℕ) (ρ ρ' K M : ℝ), 0 < ρ → ρ < ρ' →
  ∃ C, ∀ (m : WarpedMetric) (z₀ : ℂ) (c : ℂ → FieldSpace)
  (e : ℂ → BoundedPolynomialMap), m.IsSmoothPositiveOn (ball z₀ ρ') → ContDiffOn ℝ ∞ c (ball z₀ ρ') → ContDiffOn ℝ ∞ e (ball z₀ ρ') →
  (∀ z ∈ ball z₀ ρ', (e z).IsEquivariant) → IteratedFDerivBoundedOn j K e (ball z₀ ρ') →
  IteratedFDerivBoundedOn j K (fun z => (Real.exp (m.logConformalFactor z), derivAlongReal m.logConformalFactor z, derivAlongImag m.logConformalFactor z, derivAlongReal (logFirstFiberWarp m) z, derivAlongImag (logFirstFiberWarp m) z, derivAlongReal (logSecondFiberWarp m) z,
    derivAlongImag (logSecondFiberWarp m) z)) (ball z₀ ρ') →
  (∀ z ∈ ball z₀ ρ', perturbedEquations (doubletCouplings t₀ t') m e c z = 0 ∧ ‖spinorField c z‖ ≤ M ∧ ‖firstFiberPotential c z‖ ≤ M ∧ ‖secondFiberPotential c z‖ ≤ M) →
  ∃ g, IsSmoothUnitaryGauge (ball z₀ ρ') g ∧ IteratedFDerivBoundedOn j C (fun z => (potentialRe m (planarGaugeAction m g c) z, potentialIm m (planarGaugeAction m g c) z,
    firstFiberPotential (planarGaugeAction m g c) z, secondFiberPotential (planarGaugeAction m g c) z, spinorField (planarGaugeAction m g c) z)) (ball z₀ ρ)
end MonopoleEquations
