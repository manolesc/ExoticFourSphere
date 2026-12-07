import MonopoleEquations.BubblingCompactness.BlowUpScalingStatements
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

structure CoupledFieldSystemOn {r s : ℕ} {W W' W'' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']
    (γ : Fin 4 → (W' →L[ℝ] W'')) (C : ℕ → ℝ → ℝ) (κ : ℝ) (e : Frame) (S : Set RealFourSpace) (A : GaugePotential r s)
    (Γ : Connection W) (ψ : RealFourSpace → W) (Γ' : Connection W') (χ : RealFourSpace → W') (j : ℕ → RealFourSpace → ℝ) : Prop where
  jetDensityInequalities : JetDensityInequalities C 1 e S κ j
  contDiffOn_potential : ContDiffOn ℝ ∞ A S
  isMetricOn_connection : Γ.IsMetricOn S
  isMetricOn_spinorConnection : Γ'.IsMetricOn S
  contDiffOn_section : ContDiffOn ℝ ∞ ψ S
  contDiffOn_spinor : ContDiffOn ℝ ∞ χ S
  energyDensity_eq : ∀ y ∈ S, j 0 y = ∑ a, ∑ b, ‖fieldStrength e A y a b‖ ^ 2 + iteratedCovariantDerivNormSq e Γ 1 ψ y + ‖χ y‖ ^ 2
  pointwise_norm_bounds : ∀ y ∈ S, ‖selfDualFieldStrength e A y‖ ≤ κ ∧ ‖ψ y‖ ≤ κ ∧
    ‖sumCovariantDerivSq e Γ ψ y‖ ≤ κ * (1 + √(j 0 y) * √(√(j 0 y))) ∧
    ‖covariantFirstOrderOperator e Γ' γ χ y‖ ≤ κ * (1 + √(j 0 y)) ∧
    ‖sumCovariantDerivSq e Γ' χ y‖ ≤ κ * (1 + √(j 0 y) + √(j 0 y) * ‖χ y‖ + √(j 1 y) + √(iteratedCovariantDerivNormSq e Γ' 1 χ y))

def CoupledSystemHoleFilling : Prop := ∀ (r s : ℕ) (K κ : ℝ) (C : ℕ → ℝ → ℝ), ∃ ε b₀ C₁ : ℝ, 0 < ε ∧ 0 < b₀ ∧
  ∀ (W W' W'' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] [NormedAddCommGroup W''] [InnerProductSpace ℝ W'']
  (γ : Fin 4 → (W' →L[ℝ] W'')) (e : Frame) (A : GaugePotential r s) (Γ : Connection W) (ψ : RealFourSpace → W) (Γ' : Connection W')
  (χ : RealFourSpace → W') (j : ℕ → RealFourSpace → ℝ) (z : RealFourSpace) (a b : ℝ), IsAnticommutingSymbol γ → 0 < a → b ≤ b₀ →
  e.IsSmoothOn (ball z b) → FrameBoundedOn e (ball z b) 2 K → CoupledFieldSystemOn γ C κ e (annulus z a b) A Γ ψ Γ' χ j →
  IntegrableOn (j 0) (annulus z a b) → (∫ y in annulus z a b, j 0 y) ≤ ε → HoleFillingInequality (j 0) z a b C₁ 1

def AssociatedSectionJetsConverge : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι)
  (D : ι → LocalConfiguration r s V) (U : Set RealFourSpace) (e' : Frame) (W : Type) [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (act : GaugeAmbientAlgebra r s → W →L[ℝ] W)
  (ψ : ι → RealFourSpace → W), e'.IsSmoothOn U → EventuallySmoothLocally l D U → TendstoSmoothLocally (l : Filter ι) U (fun n => (D n).frame) e' →
  EventuallyJetBoundedLocally P l D U → ContDiff ℝ ∞ act → act 1 = 1 →
  (∀ a ∈ unitary (GaugeAmbientAlgebra r s), (∀ w, ‖act a w‖ = ‖w‖) ∧ ∀ b, act (a * b) = act a * act b ∧
    act (b * a) = act b * act a) →
  (∀ x ∈ U, ∃ ρ > 0, ∀ k, ∃ C : ℝ, ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (ψ n) (ball x ρ) ∧
    ∀ y ∈ ball x ρ,
      iteratedCovariantDerivNormSq (D n).frame (fun y i => fderiv ℝ act 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ((D n).potential y i))) k (ψ n) y ≤ C) →
  ∃ j' : ℕ → RealFourSpace → ℝ, ∀ k, TendstoSmoothLocally (l : Filter ι) U
    (fun n => iteratedCovariantDerivNormSq (D n).frame (fun y i => fderiv ℝ act 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ((D n).potential y i))) k (ψ n)) (j' k)

end MonopoleEquations
