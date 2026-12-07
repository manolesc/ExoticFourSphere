import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
import MonopoleEquations.RadialAndCylinderGauges.BranchedExtensionAndTypes
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PlanarFieldEquations
def ExpWeightedDerivL2BoundOutsideBall {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (R d : ℝ) (j : ℕ) (C : ℝ) (f : ℂ → A) : Prop :=
  IntegrableOn (fun z => coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j f z ^ 2) {z | R ≤ ‖z‖} ∧
    ∫ z in {z : ℂ | R ≤ ‖z‖}, coshWeight z * Real.exp (d * ‖z‖) * iteratedFDerivNorm j f z ^ 2 ≤ C
def cylinderMetric (τ : ℝ) : WarpedMetric := ⟨fun w => (warpedMetric τ).logConformalFactor (Complex.exp w) + w.re, fun w => (warpedMetric τ).firstFiberWarp (Complex.exp w),
  fun w => (warpedMetric τ).secondFiberWarp (Complex.exp w)⟩
def toCylinderFrame (c : ℂ → FieldSpace) : ℂ → FieldSpace := fieldPullback Complex.exp (fun w => rotationLift w.im 1) c
end PlanarFieldEquations
open PlanarFieldEquations

def CylinderChartProperties : Prop := (∀ τ ∈ Set.Icc (0 : ℝ) 1, ConformalCoordChange Set.univ (cylinderMetric τ) puncturedPlane (warpedMetric τ) Complex.exp (fun w => w.im) ∧
    ∀ w : ℂ, w.re ≤ -1 → (cylinderMetric τ).logConformalFactor w = coneExponent τ * w.re) ∧
  (∀ j, ∃ C, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ w : ℂ, w.re ≤ 0 →
    iteratedFDerivNorm j (derivAlongReal (logFirstFiberWarp (cylinderMetric τ))) w + iteratedFDerivNorm j (derivAlongImag (logFirstFiberWarp (cylinderMetric τ))) w + iteratedFDerivNorm j (derivAlongReal (logSecondFiberWarp (cylinderMetric τ))) w + iteratedFDerivNorm j (derivAlongImag (logSecondFiberWarp (cylinderMetric τ))) w ≤
      C * Real.exp (2 * w.re)) ∧
  ∀ a : ℝ, ∃ K : ℕ → ℝ, ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] (f : ℂ → A) (C : ℕ → ℝ),
    ContDiffOn ℝ ∞ f puncturedPlane → Monotone C →
    ((∀ j, ScaledDerivBoundNearOrigin a j (C j) f) → ExpBoundedOnLeftHalfPlane a 0 (fun j => K j * C j) fun w => f (Complex.exp w)) ∧
    (ExpBoundedOnLeftHalfPlane a 0 C (fun w => f (Complex.exp w)) → ∀ j, ScaledDerivBoundNearOrigin a j (K j * C j) f)
def NearSeedOrbitOfSmallDefectOnDisc : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∀ δ > 0, ∀ U₀ : ℝ, ∃ b > 0, ∀ (z₀ : ℂ) (c : ℂ → FieldSpace) (e : ℂ → BoundedPolynomialMap),
  ContDiffOn ℝ ∞ c (ball z₀ 5) → ContDiffOn ℝ ∞ e (ball z₀ 5) → (∀ z ∈ ball z₀ 5, (e z).IsEquivariant) →
  IteratedFDerivBoundedOn 6 b e (ball z₀ 5) → (∀ z ∈ ball z₀ 5, perturbedEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric e c z = 0 ∧ ‖spinorField c z‖ ≤ U₀) →
  IntegrableOn (planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c) (ball z₀ 5) → ∫ z in ball z₀ 5, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z ≤ b → NearBasePointOrbit δ (spinorField c z₀)
def ExteriorSolutionExpDecay : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∃ δ > 0, ∀ (R : ℝ) (c : ℂ → FieldSpace), 1 ≤ R → ContDiffOn ℝ ∞ c {z | R < ‖z‖} →
  (∀ z : ℂ, R < ‖z‖ → fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric c z = 0 ∧ InSlice δ (spinorField c z)) →
  IntegrableOn (fun z => planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z) {z | R < ‖z‖} →
  ∃ R' d, 0 < d ∧ ∀ j, ∃ C, ExpWeightedDerivL2BoundOutsideBall R' d j C (c - hyperbolicProductSeed)
def WeightedSolutionDefectIntegrable : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∀ (R₁ R₂ : ℝ) (e : ℂ → BoundedPolynomialMap), 2 ≤ R₁ → AdmissiblePerturbation R₁ R₂ (-Real.pi) e → ∀ τ y c, AdmissibleExponentsAt τ y →
  WeightedSolution t₀ t' τ y e c → IntegrableOn (fun z => planarDefectDensity t₀ t' (warpedMetric τ) c z * (warpedMetric τ).volumeDensity z) puncturedPlane
end MonopoleEquations
