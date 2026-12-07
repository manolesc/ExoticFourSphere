import MonopoleEquations.ExponentialDecay.SmallDefectDiscSolutions
import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PlanarFieldEquations
def openExterior (R : ℝ) : Set ℂ := {z | R < ‖z‖}
def closedExterior (R : ℝ) : Set ℂ := {z | R ≤ ‖z‖}
def IsNegationEquivariantOn (U : Set ℂ) (g : ℂ → GaugeAmbientAlgebra 2 2) : Prop := ∀ z ∈ U, g z * imaginaryUnitGauge = imaginaryUnitGauge * g (-z)
def coordComponents (m : WarpedMetric) (c : ℂ → FieldSpace) (z : ℂ) : GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × GaugeAlgebra × MatterSpace :=
  (potentialRe m c z, potentialIm m c z, firstFiberPotential c z, secondFiberPotential c z, spinorField c z)
def metricCoefficients (m : WarpedMetric) (z : ℂ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  (Real.exp (m.logConformalFactor z), derivAlongReal m.logConformalFactor z, derivAlongImag m.logConformalFactor z, derivAlongReal (logFirstFiberWarp m) z, derivAlongImag (logFirstFiberWarp m) z, derivAlongReal (logSecondFiberWarp m) z, derivAlongImag (logSecondFiberWarp m) z)
end PlanarFieldEquations
open PlanarFieldEquations

def ExistsUnitaryGaugeOnExterior : Prop := ∃ δ₀ > 0, ∃ C ≥ (1 : ℝ), ∀ δ ≤ δ₀, ∀ R > 0, ∀ Φ : ℂ → MatterSpace, ContDiffOn ℝ ∞ Φ (openExterior R) →
  (∀ z ∈ openExterior R, NearBasePointOrbit δ (Φ z) ∧ Φ z = bifundamentalDoubletFirstRep.positiveAction negationLift (Φ (-z))) → Tendsto Φ (cocompact ℂ) (𝓝 basePointSpinor) →
  ∃ g, IsSmoothUnitaryGauge (openExterior R) g ∧ IsNegationEquivariantOn (openExterior R) g ∧ Tendsto g (cocompact ℂ) (𝓝 1) ∧
    ∀ z ∈ openExterior R, InSlice (C * δ) (bifundamentalDoubletFirstRep.groupAction (g z) (Φ z))
def UnitaryGaugeDerivBoundsTransfer : Prop := ∃ δ > 0, (∃ C, ∀ δ' > 0, δ' ≤ δ → ∀ v, InSlice δ v → NearBasePointOrbit δ' v → ‖v - basePointSpinor‖ ≤ C * δ') ∧
  ∀ (j : ℕ) (K : ℝ), ∃ C, ∀ (m : WarpedMetric) (U : Set ℂ) (c : ℂ → FieldSpace) (h : ℂ → GaugeAmbientAlgebra 2 2) (z : ℂ), m.IsSmoothPositiveOn U → z ∈ U →
  ContDiffOn ℝ ∞ c U → IsSmoothUnitaryGauge U h → (∀ x ∈ U, InSlice δ (spinorField c x)) → IteratedFDerivBoundedOn (j + 1) K (coordComponents m (planarGaugeAction m h c)) {z} →
  IteratedFDerivBoundedOn j C (coordComponents m c) {z}
def ExteriorDerivBoundsOfSlice : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∃ δ > 0, ∀ (j : ℕ) (M K : ℝ), ∃ C, ∀ (R : ℝ) (c : ℂ → FieldSpace) (e : ℂ → BoundedPolynomialMap),
  ContDiffOn ℝ ∞ c (openExterior R) → ContDiffOn ℝ ∞ e (openExterior R) → IteratedFDerivBoundedOn (j + 1) K e (openExterior R) →
  (∀ z ∈ openExterior R, (e z).IsEquivariant ∧ perturbedEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric e c z = 0 ∧ InSlice δ (spinorField c z) ∧ ‖firstFiberPotential c z‖ ≤ M ∧ ‖secondFiberPotential c z‖ ≤ M) →
  IteratedFDerivBoundedOn j C (c - hyperbolicProductSeed) (closedExterior (R + 1 / 4))
def DeviationLeDefectDensityInSlice : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∃ δ > 0, ∃ C, ∀ (U : Set ℂ) (c : ℂ → FieldSpace), IsOpen U → ContDiffOn ℝ ∞ c U →
  (∀ z ∈ U, InSlice δ (spinorField c z)) → ∀ z ∈ U,
  ‖(c z - hyperbolicProductSeed z).fst‖ ^ 2 + ‖derivAlongReal (spinorField c) z‖ ^ 2 + ‖derivAlongImag (spinorField c) z‖ ^ 2 ≤ C * planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z
def CoshWeightedL2LeGradientOnExterior : Prop := ∀ (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
  (f : ℂ → A) (R' R : ℝ), 0 ≤ R' → R' < R → ContDiffOn ℝ 1 f (openExterior R') → Tendsto f (cocompact ℂ) (𝓝 0) →
  IntegrableOn (fun z => (‖derivAlongReal f z‖ ^ 2 + ‖derivAlongImag f z‖ ^ 2) * coshWeight z) (closedExterior R) →
  IntegrableOn (fun z => ‖f z‖ ^ 2 * coshWeight z) (closedExterior R) ∧
    ∫ z in closedExterior R, ‖f z‖ ^ 2 * coshWeight z ≤ 2 * ∫ z in closedExterior R, (‖derivAlongReal f z‖ ^ 2 + ‖derivAlongImag f z‖ ^ 2) * coshWeight z
def DefectIntegralLeAnnulusDeviation : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∀ M : ℝ, ∃ C, ∀ (R' R : ℝ) (c : ℂ → FieldSpace), 0 ≤ R' → R' < R → ContDiffOn ℝ ∞ c (openExterior R') →
  (∀ z ∈ openExterior R', fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric c z = 0) → (∀ z ∈ closedExterior R, ‖c z - hyperbolicProductSeed z‖ ≤ M) →
  IntegrableOn (fun z => ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z) (closedExterior R) →
  IntegrableOn (fun z => planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z) (closedExterior (R + 1)) ∧
    ∫ z in closedExterior (R + 1), planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z ≤ C * ∫ z in closedExterior R \ closedExterior (R + 1), ‖c z - hyperbolicProductSeed z‖ ^ 2 * coshWeight z
def ExpWeightedBoundOfTailDecay : Prop := ∀ c₁ > 0, ∃ d > 0, ∀ (j : ℕ) (K : ℕ → ℝ) (G R : ℝ), 0 ≤ R → ∃ C,
  ∀ (A : Type) [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] (u : ℂ → A),
  ContDiffOn ℝ ∞ u (openExterior R) → (∀ k, IteratedFDerivBoundedOn k (K k) u (openExterior R)) → IntegrableOn (fun z => ‖u z‖ ^ 2 * coshWeight z) (openExterior R) →
  (∀ ρ > R, ∫ z in closedExterior ρ, ‖u z‖ ^ 2 * coshWeight z ≤ G * Real.exp (-(c₁ * ρ))) → ExpWeightedDerivL2BoundOutsideBall (R + 2) d j C u
def UniformExpDecayInUnitaryGauge : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∃ δ > 0, ∀ M : ℝ, ∃ d > 0, ∀ (E R : ℝ) (j : ℕ), 0 ≤ R → ∃ C, ∀ c : ℂ → FieldSpace,
  ContDiffOn ℝ ∞ c (openExterior R) →
  (∀ z ∈ openExterior R, fieldEquations (doubletCouplings t₀ t') hyperbolicPlaneProductMetric c z = 0 ∧ InSlice δ (spinorField c z) ∧ ‖firstFiberPotential c z‖ ≤ M ∧ ‖secondFiberPotential c z‖ ≤ M) →
  Tendsto (spinorField c) (cocompact ℂ) (𝓝 basePointSpinor) → IntegrableOn (fun z => planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z) (openExterior R) →
  ∫ z in openExterior R, planarDefectDensity t₀ t' hyperbolicPlaneProductMetric c z * coshWeight z ≤ E → ExpWeightedDerivL2BoundOutsideBall (R + 3) d j C (c - hyperbolicProductSeed)
def GaugeDecayOfTransformedFieldDecay : Prop := ∀ (R R' : ℝ) (c : ℂ → FieldSpace) (g : ℂ → GaugeAmbientAlgebra 2 2), 0 ≤ R → R < R' → ContDiffOn ℝ ∞ c (openExterior R) →
  IsSmoothUnitaryGauge (openExterior R) g → Tendsto g (cocompact ℂ) (𝓝 1) → (∀ j, ∃ C, ExpWeightedDerivL2BoundOutsideBall R' 0 j C (c - hyperbolicProductSeed)) →
  (∀ j, ∃ C, ExpWeightedDerivL2BoundOutsideBall R' 0 j C (planarGaugeAction hyperbolicPlaneProductMetric g c - hyperbolicProductSeed)) → ∀ j, ∃ C, ExpWeightedDerivL2BoundOutsideBall (R' + 1) 0 j C fun z => g z - 1
def MetricCoefficientsBounded : Prop := (∀ s₁ : ℝ, ∃ K : ℕ → ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) 1, (cylinderMetric τ).IsSmoothPositiveOn Set.univ ∧
    ExpBoundedOnLeftHalfPlane 0 s₁ K (metricCoefficients (cylinderMetric τ)) ∧ ExpBoundedOnLeftHalfPlane (coneExponent τ) s₁ K fun w => Real.exp ((cylinderMetric τ).logConformalFactor w)) ∧
  ∀ j, ∃ K, IteratedFDerivBoundedOn j K (metricCoefficients hyperbolicPlaneProductMetric) Set.univ
def UniformExpBoundsOnLeftHalfPlane : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∀ M Y s₁ μ : ℝ, 0 ≤ s₁ → 0 < μ → ∃ C : ℕ → ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ (y : Fin 4 → ℝ)
  (u : ℂ → FieldSpace), ‖y‖ ≤ Y → ContDiffOn ℝ ∞ u (leftHalfPlane (s₁ + μ)) →
  (∀ w ∈ leftHalfPlane (s₁ + μ), fieldEquations (doubletCouplings t₀ t') (cylinderMetric τ) u w = 0 ∧ potentialRe (cylinderMetric τ) u w = 0 ∧
    ‖spinorField u w‖ ≤ M ∧ ‖firstFiberPotential u w‖ ≤ M ∧ ‖secondFiberPotential u w‖ ≤ M) → (∃ C', ExpBoundedOnLeftHalfPlane (1 / 10) 0 C' (shiftedPotentialIm τ y u)) →
  ExpBoundedOnLeftHalfPlane (2 * coneExponent τ) s₁ C (shiftedPotentialIm τ y u) ∧ ExpBoundedOnLeftHalfPlane 0 s₁ C (fiberPotentials u) ∧ ExpBoundedOnLeftHalfPlane 0 s₁ C (spinorField u)
def GaugeExtensionByCutoff : Prop :=
  (∀ (R : ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2), 0 < R → IsSmoothUnitaryGauge (openExterior R) g → IsNegationEquivariantOn (openExterior R) g → Tendsto g (cocompact ℂ) (𝓝 1) →
    ∃ G, IsSmoothUnitaryGauge Set.univ G ∧ IsNegationEquivariantOn Set.univ G ∧ (∀ z ∈ closedExterior (R + 1 / 2), G z = g z) ∧
      ∀ z : ℂ, ‖z‖ ≤ R + 1 / 4 → G z = 1) ∧
  ∀ (R : ℝ) (g : ℂ → GaugeAmbientAlgebra 2 2), 0 < R → IsSmoothUnitaryGauge (puncturedPlane ∩ ball 0 R) g → IsNegationEquivariantOn (puncturedPlane ∩ ball 0 R) g →
    Tendsto g (𝓝[≠] 0) (𝓝 1) → ∃ ρ > 0, ∃ G, 2 * ρ < R ∧ IsSmoothUnitaryGauge puncturedPlane G ∧ IsNegationEquivariantOn puncturedPlane G ∧
      (∀ z ∈ puncturedPlane, ‖z‖ ≤ ρ → G z = g z) ∧ ∀ z ∈ closedExterior (2 * ρ), G z = 1
def ExistsUniformTransitionGaugeExtension : Prop := ∀ (R : ℝ) (gi go : ℕ → ℂ → GaugeAmbientAlgebra 2 2) (K : ℕ → ℝ), 1 ≤ R →
  (∀ n, IsSmoothUnitaryGauge (puncturedPlane ∩ ball 0 (R + 2)) (gi n) ∧ IsNegationEquivariantOn (puncturedPlane ∩ ball 0 (R + 2)) (gi n) ∧ Tendsto (gi n) (𝓝[≠] 0) (𝓝 1) ∧
    IsSmoothUnitaryGauge (openExterior R) (go n) ∧ IsNegationEquivariantOn (openExterior R) (go n) ∧ Tendsto (go n) (cocompact ℂ) (𝓝 1) ∧
    ∀ j, IteratedFDerivBoundedOn j (K j) (fun z => go n z * star (gi n z)) (closedExterior (R + 1 / 4) ∩ ball 0 (R + 7 / 4))) →
  ∃ (φ : ℕ → ℕ) (k : ℕ → ℂ → GaugeAmbientAlgebra 2 2) (ρ : ℝ) (C : ℕ → ℝ), StrictMono φ ∧ 0 < ρ ∧ ∀ n,
    IsSmoothUnitaryGauge (ball 0 (R + 3 / 2)) (k n) ∧ IsNegationEquivariantOn (ball 0 (R + 3 / 2)) (k n) ∧ (∀ z : ℂ, ‖z‖ ≤ ρ → k n z = 1) ∧
    (∀ z ∈ closedExterior (R + 1) ∩ ball 0 (R + 3 / 2), k n z = go (φ n) z * star (gi (φ n) z)) ∧
    ∀ j, IteratedFDerivBoundedOn j (C j) (k n) (ball 0 (R + 3 / 2))
def PuncturedDiscBoundsOfCylinderBounds : Prop := ∀ (Y s₁ ρ : ℝ) (C' : ℕ → ℝ), 0 < ρ → 0 < s₁ → ∃ C : ℕ → ℝ, ∀ τ ∈ Set.Icc (0 : ℝ) 1,
  ∀ (y : Fin 4 → ℝ) (c : ℂ → FieldSpace) (k : ℂ → GaugeAmbientAlgebra 2 2) (R : ℝ), ‖y‖ ≤ Y → 1 < R → R ≤ Real.exp s₁ →
  ContDiffOn ℝ ∞ c (puncturedPlane ∩ ball 0 R) → IsSmoothUnitaryGauge (ball 0 R) k → (∀ z : ℂ, ‖z‖ ≤ ρ → k z = 1) →
  (∀ j, IteratedFDerivBoundedOn j (C' j) k (ball 0 R)) → (∀ w ∈ leftHalfPlane (Real.log R), potentialRe (cylinderMetric τ) (toCylinderFrame c) w = 0) →
  ExpBoundedOnLeftHalfPlane (2 * coneExponent τ) s₁ C' (shiftedPotentialIm τ y (toCylinderFrame c)) → ExpBoundedOnLeftHalfPlane 0 s₁ C' (fiberPotentials (toCylinderFrame c)) → ExpBoundedOnLeftHalfPlane 0 s₁ C' (spinorField (toCylinderFrame c)) →
  let v := planarGaugeAction (warpedMetric τ) k c - referenceConfiguration τ y
  ∀ j, ScaledDerivBoundNearOrigin (1 / 5 - coneExponent τ) j (C j) (fun z => ((v z).fst 0, (v z).fst 2)) ∧
    ScaledDerivBoundNearOrigin 0 j (C j) (fun z => ((v z).fst 1, (v z).fst 3)) ∧ ScaledDerivBoundNearOrigin 0 j (C j) (fun z => (v z).snd) ∧
    IteratedFDerivBoundedOn j (C j) v (closedExterior (1 / 2) ∩ ball 0 R) ∧ IteratedFDerivBoundedOn j (C j) (coordComponents (warpedMetric τ) c) (closedExterior (1 / 2) ∩ ball 0 R)
def ExistsInnerOuterGaugesWithBounds : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' → ∃ δ > 0, ∀ M : ℝ, ∃ d > 0, ∀ (R R₁ R₂ Y : ℝ) (K : ℕ → ℝ), 2 ≤ R → R + 6 ≤ R₁ →
  ∃ C : ℕ → ℝ, ∀ τ y (e : ℂ → BoundedPolynomialMap) c, AdmissibleExponentsAt τ y → ‖y‖ ≤ Y → AdmissiblePerturbation R₁ R₂ (-Real.pi) e →
  (∀ j, IteratedFDerivBoundedOn j (K j) e Set.univ) → WeightedSolution t₀ t' τ y e c → APrioriBounds t₀ t' τ M c → (∀ z ∈ openExterior R, NearBasePointOrbit δ (spinorField c z)) →
  ∃ gi go : ℂ → GaugeAmbientAlgebra 2 2, IsSmoothUnitaryGauge (puncturedPlane ∩ ball 0 (R + 3)) gi ∧ IsNegationEquivariantOn (puncturedPlane ∩ ball 0 (R + 3)) gi ∧
    (∀ j, ∃ C', ScaledDerivBoundNearOrigin (1 / 10) j C' fun z => gi z - 1) ∧
    (∀ w ∈ leftHalfPlane (Real.log (R + 3)), potentialRe (cylinderMetric τ) (toCylinderFrame (planarGaugeAction (warpedMetric τ) gi c)) w = 0) ∧
    ExpBoundedOnLeftHalfPlane (2 * coneExponent τ) (Real.log (R + 2)) C (shiftedPotentialIm τ y (toCylinderFrame (planarGaugeAction (warpedMetric τ) gi c))) ∧
    ExpBoundedOnLeftHalfPlane 0 (Real.log (R + 2)) C (fiberPotentials (toCylinderFrame (planarGaugeAction (warpedMetric τ) gi c))) ∧
    ExpBoundedOnLeftHalfPlane 0 (Real.log (R + 2)) C (spinorField (toCylinderFrame (planarGaugeAction (warpedMetric τ) gi c))) ∧
    IsSmoothUnitaryGauge (openExterior R) go ∧ IsNegationEquivariantOn (openExterior R) go ∧ Tendsto go (cocompact ℂ) (𝓝 1) ∧
    (∀ j, ExpWeightedDerivL2BoundOutsideBall (R + 1) d j (C j) (planarGaugeAction hyperbolicPlaneProductMetric go c - hyperbolicProductSeed) ∧ ∃ C', ExpWeightedDerivL2BoundOutsideBall (R + 1) 0 j C' fun z => go z - 1) ∧
    ∀ j, IteratedFDerivBoundedOn j (C j) (fun z => go z * star (gi z)) (closedExterior (R + 1 / 4) ∩ ball 0 (R + 7 / 4))
end MonopoleEquations
