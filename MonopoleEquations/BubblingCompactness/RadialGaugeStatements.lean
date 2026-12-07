import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

def ExistsGaugeAlongHomotopy : Prop := ∀ (r s : ℕ) (U Ω Ω₀ : Set RealFourSpace) (H : ℝ × RealFourSpace → RealFourSpace) (A : GaugePotential r s)
  (g₀ : RealFourSpace → GaugeAmbientAlgebra r s), IsOpen U → IsOpen Ω → IsOpen Ω₀ → Ω₀ ⊆ Ω → ContDiffOn ℝ ∞ A Ω → IsSmoothUnitaryOn g₀ Ω₀ →
  ContDiffOn ℝ ∞ H (univ ×ˢ U) → MapsTo H (univ ×ˢ U) Ω → (∀ x ∈ U, H (0, x) ∈ Ω₀ ∧ H (1, x) = x) →
  ∃ g : ℝ × RealFourSpace → GaugeAmbientAlgebra r s, IsSmoothUnitaryOn g (Ioo (-1 : ℝ) 2 ×ˢ U) ∧ (∀ x ∈ U, g (0, x) = g₀ (H (0, x))) ∧
    (∀ t ∈ Ioo (-1 : ℝ) 2, ∀ x ∈ U, HasDerivAt (fun t => g (t, x))
      (g (t, x) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (∑ m, fderiv ℝ H (t, x) (1, 0) m • A (H (t, x)) m)) t) ∧
    ∀ x ∈ U, ∀ i, gaugeTransform Frame.flat (fun y => g (1, y)) A x i =
      (∑ n, fderiv ℝ H (0, x) (0, EuclideanSpace.single i 1) n • gaugeTransform Frame.flat g₀ A (H (0, x)) n) +
      ∫ t in (0 : ℝ)..1, InfinitesimalGaugeAlgebra.adjointAction (g (t, x))
        (∑ m, ∑ n, (fderiv ℝ H (t, x) (1, 0) m * fderiv ℝ H (t, x) (0, EuclideanSpace.single i 1) n) •
          fieldStrength Frame.flat A (H (t, x)) m n)

def ExistsDecayingRadialGaugeOnAnnulus : Prop := ∀ (r s : ℕ) (δ : ℝ), 0 < δ → δ ≤ 1 → ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
  ∀ (A : GaugePotential r s) (p : RealFourSpace) (a b η : ℝ), 0 < a → 4 * a ≤ b → η ≤ ε → ContDiffOn ℝ ∞ A (annulus p a b) →
  (∀ x ∈ annulus p a b, ∀ i j, ‖fieldStrength Frame.flat A x i j‖ ≤
    η * ((a / ‖x - p‖) ^ δ + (‖x - p‖ / b) ^ δ) / ‖x - p‖ ^ 2) →
  ∃ g, IsSmoothUnitaryOn g (annulus p a b) ∧ IsRadialGauge Frame.flat (gaugeTransform Frame.flat g A) p (annulus p a b) ∧
    ∀ x ∈ annulus p a b, ‖gaugeTransform Frame.flat g A x‖ ≤
      C * η * ((a / ‖x - p‖) ^ δ + (‖x - p‖ / b) ^ δ) / ‖x - p‖

end MonopoleEquations
