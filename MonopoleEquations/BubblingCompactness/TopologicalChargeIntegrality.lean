import MonopoleEquations.BubblingCompactness.GaugeFixingStatements
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

def IntegralFDerivCompMulDetEqZero : Prop := ∀ (Ω K : Set RealFourSpace) (G : RealFourSpace → RealFourSpace) (ψ : RealFourSpace → ℝ) (v : RealFourSpace), IsOpen Ω → IsCompact K →
  K ⊆ Ω → ContDiffOn ℝ ∞ G Ω → ContDiff ℝ ∞ ψ → (∀ x ∈ Ω \ K, G x ∉ tsupport ψ) →
  ∫ x in Ω, fderiv ℝ ψ (G x) v * (fderiv ℝ G x).det = 0

def SignedAreaFormula : Prop := ∀ (Ω K : Set RealFourSpace) (G : RealFourSpace → RealFourSpace), IsOpen Ω → IsCompact K → K ⊆ Ω →
  ContDiffOn ℝ ∞ G Ω → ∃ N : RealFourSpace → ℝ, Integrable N ∧ (∀ᵐ y, ∃ n : ℤ, N y = n) ∧
    ∀ φ : RealFourSpace → ℝ, Continuous φ → (∃ C, ∀ y, |φ y| ≤ C) →
      ∫ x in K, φ (G x) * (fderiv ℝ G x).det = ∫ y, φ y * N y

def DegreeIsInteger : Prop := ∀ (Ω K : Set RealFourSpace) (G : RealFourSpace → RealFourSpace), IsOpen Ω → IsCompact K → K ⊆ Ω →
  ContDiffOn ℝ ∞ G Ω → (∀ x ∈ Ω \ K, 1 ≤ ‖G x‖) → ∃ n : ℤ, ∀ φ : RealFourSpace → ℝ, Continuous φ →
    tsupport φ ⊆ ball 0 1 → ∫ x in Ω, φ (G x) * (fderiv ℝ G x).det = n * ∫ y, φ y

variable {r s : ℕ}

def flatTopologicalChargeDensity (f : GaugeFactor r s) (A : GaugePotential r s) (x : RealFourSpace) : ℝ := topologicalChargeDensity f (fieldStrength Frame.flat A x)

def FlatChargeInvariantUnderCompactVariation : Prop := ∀ (r s : ℕ) (Ω K : Set RealFourSpace) (A A' : GaugePotential r s) (f : GaugeFactor r s), IsOpen Ω →
  IsCompact K → K ⊆ Ω → ContDiffOn ℝ ∞ A Ω → ContDiffOn ℝ ∞ A' Ω → EqOn A A' (Ω \ K) →
  ∫ x in Ω, (flatTopologicalChargeDensity f A x - flatTopologicalChargeDensity f A' x) = 0

def coordsToQuaternion (y : RealFourSpace) : ℍ := quaternionMk (y 0) (y 1) (y 2) (y 3)

def ExistsUnitChargeModelPotential : Prop := ∃ A : GaugePotential 1 0, ContDiff ℝ ∞ A ∧
  (∀ y : RealFourSpace, 1 / 2 ≤ ‖y‖ → ∀ i k, A y i (.inl (0, k)) = -(imCoords (quaternionBasis i * star (coordsToQuaternion y)) k) / ‖y‖ ^ 2) ∧
  (∀ y : RealFourSpace, 1 / 2 ≤ ‖y‖ → flatTopologicalChargeDensity (.inl 0) A y = 0) ∧
  |∫ y, flatTopologicalChargeDensity (.inl 0) A y| = 8 * Real.pi ^ 2

def FlatChargeIntegrality : Prop := ∀ (r s : ℕ) (Ω K : Set RealFourSpace) (A : GaugePotential r s) (g : RealFourSpace → GaugeAmbientAlgebra r s) (f : GaugeFactor r s),
  IsOpen Ω → IsCompact K → K ⊆ Ω → ContDiffOn ℝ ∞ A Ω → IsSmoothUnitaryOn g (Ω \ K) →
  EqOn A (gaugeTransform Frame.flat g 0) (Ω \ K) →
  ∃ n : ℤ, (f.isRight → n = 0) ∧ ∫ x in Ω, flatTopologicalChargeDensity f A x = 8 * Real.pi ^ 2 * n

def OscillationLeDerivBound : Prop := ∀ (O K : Set RealFourSpace), IsOpen O → IsCompact K → IsPreconnected K → K ⊆ O →
  ∃ C : ℝ, 0 < C ∧ ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (f : RealFourSpace → W) (M : ℝ),
    DifferentiableOn ℝ f O → (∀ x ∈ O, ‖fderiv ℝ f x‖ ≤ M) → ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * M

def annulus (p : RealFourSpace) (a b : ℝ) : Set RealFourSpace := ball p b \ closedBall p a

def GaugeAmbientAlgebra.factorwiseNormalize (a : GaugeAmbientAlgebra r s) : GaugeAmbientAlgebra r s := (fun i => ‖a.1 i‖⁻¹ • a.1 i, fun j => ‖a.2 j‖⁻¹ • a.2 j)

def GaugeAmbientAlgebra.unitaryThickening (r s : ℕ) (c : ℝ) : Set (GaugeAmbientAlgebra r s) := {a | ∃ u ∈ unitary (GaugeAmbientAlgebra r s), ‖a - u‖ < c}

def FactorwiseNormalizeIsSmoothRetraction : Prop := ∀ r s : ℕ, IsCompact (unitary (GaugeAmbientAlgebra r s) : Set (GaugeAmbientAlgebra r s)) ∧
  (∀ u ∈ unitary (GaugeAmbientAlgebra r s), ‖u‖ ≤ 1 ∧ GaugeAmbientAlgebra.factorwiseNormalize u = u ∧ ∀ a, ‖u * a‖ = ‖a‖ ∧ ‖a * u‖ = ‖a‖) ∧
  (∀ c, IsOpen (GaugeAmbientAlgebra.unitaryThickening r s c)) ∧ ContDiffOn ℝ ∞ GaugeAmbientAlgebra.factorwiseNormalize (GaugeAmbientAlgebra.unitaryThickening r s 1) ∧
  (∀ a ∈ GaugeAmbientAlgebra.unitaryThickening r s 1, GaugeAmbientAlgebra.factorwiseNormalize a ∈ unitary (GaugeAmbientAlgebra r s)) ∧
  (∀ u ∈ unitary (GaugeAmbientAlgebra r s), ∀ v ∈ unitary (GaugeAmbientAlgebra r s), ∀ a,
    GaugeAmbientAlgebra.factorwiseNormalize (u * a * v) = u * GaugeAmbientAlgebra.factorwiseNormalize a * v) ∧
  (∀ k, ∃ C : ℝ, ∀ a ∈ GaugeAmbientAlgebra.unitaryThickening r s (1 / 2), ‖iteratedFDeriv ℝ k GaugeAmbientAlgebra.factorwiseNormalize a‖ ≤ C)

def HalfAnnulusGaugeExists : Prop := ∀ r s : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (A : GaugePotential r s) (δ σ : ℝ), (σ = 1 ∨ σ = -1) →
  ContDiffOn ℝ ∞ A (annulus 0 (1 / 2) 2) →
  (∀ x ∈ annulus 0 (1 / 2) 2, ∀ i j, ‖fieldStrength Frame.flat A x i j‖ ≤ δ) →
  ∃ g, IsSmoothUnitaryOn g (annulus 0 (1 / 2) 2 ∩ {x | -‖x‖ / 2 < σ * x 0}) ∧
    ∀ x ∈ annulus (0 : RealFourSpace) (1 / 2) 2 ∩ {x | -‖x‖ / 2 < σ * x 0}, ‖gaugeTransform Frame.flat g A x‖ ≤ C * δ

def AnnulusGaugeBoundedByCurvature : Prop := ∀ r s : ℕ, ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (A : GaugePotential r s) (p : RealFourSpace) (ρ δ : ℝ),
  0 < ρ → δ ≤ ε → ContDiffOn ℝ ∞ A (annulus p (ρ / 2) (2 * ρ)) →
  (∀ x ∈ annulus p (ρ / 2) (2 * ρ), ∀ i j, ‖fieldStrength Frame.flat A x i j‖ ≤ δ / ρ ^ 2) →
  ∃ g, IsSmoothUnitaryOn g (annulus p (2 * ρ / 3) (3 * ρ / 2)) ∧
    ∀ x ∈ annulus p (2 * ρ / 3) (3 * ρ / 2), ‖gaugeTransform Frame.flat g A x‖ ≤ C * δ / ρ

def AnnulusCutoffToPureGauge : Prop := ∀ r s : ℕ, ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (A : GaugePotential r s) (p : RealFourSpace) (ρ δ : ℝ)
  (out : Bool), 0 < ρ → δ ≤ ε → ContDiffOn ℝ ∞ A (annulus p (ρ / 2) (2 * ρ)) →
  (∀ x ∈ annulus p (ρ / 2) (2 * ρ), ∀ i j, ‖fieldStrength Frame.flat A x i j‖ ≤ δ / ρ ^ 2) →
  ∃ (g : RealFourSpace → GaugeAmbientAlgebra r s) (A' : GaugePotential r s), IsSmoothUnitaryOn g (annulus p (2 * ρ / 3) (3 * ρ / 2)) ∧
    ContDiffOn ℝ ∞ A' (annulus p (2 * ρ / 3) (3 * ρ / 2)) ∧
    (∀ x ∈ annulus p (2 * ρ / 3) (3 * ρ / 2), (∀ i j, ‖fieldStrength Frame.flat A' x i j‖ ≤ C * δ / ρ ^ 2) ∧
      ‖A' x - A x‖ ≤ C * δ / ρ) ∧
    (if out then EqOn A' A (annulus p (2 * ρ / 3) (11 * ρ / 10)) ∧
        EqOn A' (gaugeTransform Frame.flat g 0) (annulus p (5 * ρ / 4) (3 * ρ / 2))
      else EqOn A' A (annulus p (9 * ρ / 10) (3 * ρ / 2)) ∧
        EqOn A' (gaugeTransform Frame.flat g 0) (annulus p (2 * ρ / 3) (4 * ρ / 5)))

def PuncturedBallCharacteristicIntegralNearInteger : Prop := ∀ r s : ℕ, ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ (J : Type) [Fintype J] (A : GaugePotential r s)
  (x₀ : RealFourSpace) (ρ δ : ℝ) (p : J → RealFourSpace) (σ δ' : J → ℝ), 0 < ρ → δ ≤ ε → (∀ j, 0 < σ j ∧ δ' j ≤ ε) →
  (∀ j, ball (p j) (2 * σ j) ⊆ ball x₀ (ρ / 2)) →
  (Pairwise fun i j => Disjoint (ball (p i) (2 * σ i)) (ball (p j) (2 * σ j))) →
  ContDiffOn ℝ ∞ A (ball x₀ (2 * ρ) \ ⋃ j, closedBall (p j) (σ j / 2)) →
  (∀ x ∈ annulus x₀ (ρ / 2) (2 * ρ), ∀ a b, ‖fieldStrength Frame.flat A x a b‖ ≤ δ / ρ ^ 2) →
  (∀ j, ∀ x ∈ annulus (p j) (σ j / 2) (2 * σ j), ∀ a b, ‖fieldStrength Frame.flat A x a b‖ ≤ δ' j / σ j ^ 2) →
  ∀ f : GaugeFactor r s, ∃ n : ℤ, (f.isRight → n = 0) ∧
    |(∫ x in ball x₀ ρ \ ⋃ j, closedBall (p j) (σ j), flatTopologicalChargeDensity f A x) - 8 * Real.pi ^ 2 * n| ≤
      C * (δ ^ 2 + ∑ j, δ' j ^ 2)

end MonopoleEquations
