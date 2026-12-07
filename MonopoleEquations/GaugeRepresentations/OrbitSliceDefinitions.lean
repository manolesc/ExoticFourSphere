import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAndRepresentations
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
namespace QuaternionicRepresentation
variable (P : QuaternionicRepresentation r s V)
def orbit (v₀ : V) : Set V := {v | ∃ g ∈ unitary (GaugeAmbientAlgebra r s), v = P.groupAction g v₀}
def slice (v₀ : V) : Set V := {φ | ∀ ξ, ⟪P.infinitesimalAction ξ v₀, φ⟫ = 0}
structure IsSliceOfRadius (v₀ : V) (δ : ℝ) : Prop where
  radius_pos : 0 < δ
  infDist_orbit_eq_norm : ∀ φ ∈ P.slice v₀, ‖φ‖ < δ → Metric.infDist (v₀ + φ) (P.orbit v₀) = ‖φ‖
  exists_smooth_gauge_into_slice : ∀ v₁, Metric.infDist v₁ (P.orbit v₀) < δ → ∃ (W : Set V) (γ : V → GaugeAmbientAlgebra r s), IsOpen W ∧ v₁ ∈ W ∧
    ContDiffOn ℝ ∞ γ W ∧ ∀ v ∈ W, γ v ∈ unitary (GaugeAmbientAlgebra r s) ∧ P.groupAction (γ v) v - v₀ ∈ P.slice v₀ ∧
      ‖P.groupAction (γ v) v - v₀‖ < δ
  eq_and_groupAction_eq_one_of_mem_slice : ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ φ ∈ P.slice v₀, ∀ φ' ∈ P.slice v₀, ‖φ‖ < δ → ‖φ'‖ < δ →
    P.groupAction g (v₀ + φ) = v₀ + φ' → φ' = φ ∧ P.groupAction g = 1
end QuaternionicRepresentation
def InfinitesimalGaugeAlgebra.unitaryChart (ξ : InfinitesimalGaugeAlgebra r s) : GaugeAmbientAlgebra r s :=
  (fun a => ‖(1 + InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 a‖⁻¹ • (1 + InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 a, fun b => ‖(1 + InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 b‖⁻¹ • (1 + InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 b)
def UnitaryChartSmoothLocalInverse : Prop := ∀ r s : ℕ, ContDiff ℝ ∞ (InfinitesimalGaugeAlgebra.unitaryChart : InfinitesimalGaugeAlgebra r s → GaugeAmbientAlgebra r s) ∧ InfinitesimalGaugeAlgebra.unitaryChart (0 : InfinitesimalGaugeAlgebra r s) = 1 ∧
  (∀ ξ : InfinitesimalGaugeAlgebra r s, InfinitesimalGaugeAlgebra.unitaryChart ξ ∈ unitary (GaugeAmbientAlgebra r s) ∧ star (InfinitesimalGaugeAlgebra.unitaryChart ξ) = InfinitesimalGaugeAlgebra.unitaryChart (-ξ)) ∧
  HasFDerivAt (InfinitesimalGaugeAlgebra.unitaryChart : InfinitesimalGaugeAlgebra r s → GaugeAmbientAlgebra r s) InfinitesimalGaugeAlgebra.toGaugeAlgebra 0 ∧
  ∃ lg : GaugeAmbientAlgebra r s → InfinitesimalGaugeAlgebra r s, ContDiffOn ℝ ∞ lg (Metric.ball 1 1) ∧ lg 1 = 0 ∧
    (∀ g ∈ unitary (GaugeAmbientAlgebra r s), g ∈ Metric.ball (1 : GaugeAmbientAlgebra r s) 1 → InfinitesimalGaugeAlgebra.unitaryChart (lg g) = g)
def ExistsLocalSliceChart : Prop := ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (v₀ : V), P.IsQuaternionicUnitary → (∀ ξ, P.infinitesimalAction ξ v₀ = 0 → ξ = 0) →
  ∃ (ε : ℝ) (ξ : V → InfinitesimalGaugeAlgebra r s) (φ : V → V), 0 < ε ∧ ContDiffOn ℝ ∞ ξ (Metric.ball v₀ ε) ∧
    ContDiffOn ℝ ∞ φ (Metric.ball v₀ ε) ∧ ξ v₀ = 0 ∧ φ v₀ = 0 ∧
    (∀ v ∈ Metric.ball v₀ ε, φ v ∈ P.slice v₀ ∧ P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart (ξ v)) (v₀ + φ v) = v) ∧
    ∀ η η' ψ ψ', ‖η‖ < ε → ‖η'‖ < ε → ψ ∈ P.slice v₀ → ψ' ∈ P.slice v₀ → ‖ψ‖ < ε → ‖ψ'‖ < ε →
      P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart η) (v₀ + ψ) = P.groupAction (InfinitesimalGaugeAlgebra.unitaryChart η') (v₀ + ψ') → η = η' ∧ ψ = ψ'
def ExistsSliceOfFreeOrbit : Prop := ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (v₀ : V), P.IsQuaternionicUnitary → (∀ ξ, P.infinitesimalAction ξ v₀ = 0 → ξ = 0) →
  (∀ g ∈ unitary (GaugeAmbientAlgebra r s), P.groupAction g v₀ = v₀ → P.groupAction g = 1) →
  ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∀ δ, 0 < δ → δ ≤ δ₁ → P.IsSliceOfRadius v₀ δ
end MonopoleEquations
