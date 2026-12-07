import MonopoleEquations.BubblingCompactness.GaugeConvergenceStatements
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

structure JetDensityInequalities (C : ℕ → ℝ → ℝ) (N : ℕ) (e : Frame) (S : Set RealFourSpace) (κ : ℝ) (j : ℕ → RealFourSpace → ℝ) :
    Prop where
  frame_isSmoothOn : e.IsSmoothOn S
  scale_nonneg : 0 ≤ κ
  contDiffOn : ∀ k, ContDiffOn ℝ ∞ (j k) S
  nonneg : ∀ k, ∀ x ∈ S, 0 ≤ j k x
  frameGradientSq_le : ∀ k ≤ N, ∀ x ∈ S, frameGradientSq e (j k) x ≤ 4 * j k x * j (k + 1) x
  le_frameSumSecondDeriv : ∀ k ≤ N, ∀ ε > 0, ∀ x ∈ S, ∀ t, κ ≤ t → (∀ i ≤ k, j i x ≤ t ^ (2 * i + 4)) →
    (2 - ε) * j (k + 1) x - C k ε * t ^ (2 * k + 6) ≤ frameSumSecondDeriv e (j k) x

def LocalConfigurationJetInequalities : Prop := ForallRepresentation fun r s V _ _ P τ => ∃ C : ℕ → ℝ → ℝ, ∀ (D : LocalConfiguration r s V) (N : ℕ)
  (S : Set RealFourSpace) (κ : ℝ), D.IsSmooth → IsOpen S → S ⊆ D.domain → 0 ≤ κ → D.BackgroundJetBoundOn P τ (N + 3) S κ →
  JetDensityInequalities C N D.frame S κ (D.jetNormSq P)

def WeightedSectionJetInequalities : Prop := ∀ (ι R W : Type) [NormedAddCommGroup R] [InnerProductSpace ℝ R]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] (F : FramedScaleFamily ι) (ΓR : ι → Connection R) (Γ : ι → Connection W)
  (B : R →L[ℝ] W →L[ℝ] W) (f : Fin 4 → Fin 4 → ι → RealFourSpace → R) (s : ι → RealFourSpace → W)
  (Bg : ι → ℕ → RealFourSpace → ℝ → Prop),
  (∀ n x i u v, Γ n x i (B u v) = B (ΓR n x i u) v + B u (Γ n x i v)) →
  (∀ n, ∀ x ∈ F.domain n, ∀ i j, curvature (F.frame n) (Γ n) x i j = B (f i j n x)) →
  (∀ i j, F.HasWeight ΓR (f i j) 2 2) →
  (∀ i j k, F.HasWeight (fun _ => (0 : Connection ℝ)) (fun n => (F.frame n).structureCoeff i j k) 1 1) →
  (∀ n, (Γ n).IsMetricOn (F.domain n)) → F.HasWeight Γ s 2 2 →
  F.HasWeight Γ (fun n => sumCovariantDerivSq (F.frame n) (Γ n) (s n)) 4 3 →
  (∀ n d d' x t t', d' ≤ d → t ≤ t' → Bg n d x t → Bg n d' x t') →
  (∀ n d x t, 0 ≤ t → Bg n d x t → JetsBoundedByScale (F.frame n) (Γ n) (s n) 2 d x t → F.jetBound n d x t) →
  ∃ C : ℕ → ℝ → ℝ, ∀ n (N : ℕ) (S : Set RealFourSpace) (κ : ℝ), IsOpen S → S ⊆ F.domain n → 0 ≤ κ →
    (∀ x ∈ S, Bg n (N + 3) x κ) → JetDensityInequalities C N (F.frame n) S κ fun k => iteratedCovariantDerivNormSq (F.frame n) (Γ n) k (s n)

def SmallEnergyRegularity : Prop := ∀ (K : ℝ) (C : ℕ → ℝ → ℝ), ∃ ε C' : ℝ, 0 < ε ∧ 0 < C' ∧
  ∀ (e : Frame) (j : ℕ → RealFourSpace → ℝ) (x : RealFourSpace) (ρ κ : ℝ), 0 < ρ → ρ ≤ 1 → FrameBoundedOn e (ball x ρ) 2 K →
  JetDensityInequalities C 0 e (ball x ρ) κ j → IntegrableOn (j 0) (ball x ρ) → (∫ y in ball x ρ, j 0 y) ≤ ε →
  j 0 x ≤ C' * (κ ^ 6 * ρ ^ 2 + (∫ y in ball x ρ, j 0 y) / ρ ^ 4)

def HigherJetRegularity : Prop := ∀ (K : ℝ) (C : ℕ → ℝ → ℝ) (k : ℕ), ∃ C' : ℝ, 0 < C' ∧
  ∀ (e : Frame) (j : ℕ → RealFourSpace → ℝ) (x : RealFourSpace) (ρ t : ℝ), 0 < ρ → ρ ≤ 1 → FrameBoundedOn e (ball x ρ) 1 K →
  JetDensityInequalities C k e (ball x ρ) t j → (∀ y ∈ ball x ρ, j 0 y ≤ t ^ 4) →
  j k x ≤ C' * t ^ 4 * (t + 1 / ρ) ^ (2 * k)

def PuncturedJetDensityBounded : Prop := ∀ (C : ℕ → ℝ → ℝ) (e : Frame) (j : ℕ → RealFourSpace → ℝ) (z : RealFourSpace) (R δ K ρ : ℝ),
  0 < δ → 0 < ρ → e.IsSmoothOn (ball z R) → (∀ N, ∃ κ, JetDensityInequalities C N e (ball z R \ {z}) κ j) →
  (∀ y ∈ ball z ρ \ {z}, j 0 y ≤ K * ‖y - z‖ ^ (δ - 4)) →
  ∀ R' < R, ∀ k, ∃ M, ∀ y ∈ ball z R' \ {z}, j k y ≤ M

def JetInequalitiesRestrictLocalLimit : Prop := ∀ (C : ℕ → ℝ → ℝ) (N : ℕ) (κ : ℝ) (e' : Frame) (j' : ℕ → RealFourSpace → ℝ) (U : Set RealFourSpace),
  (JetDensityInequalities C N e' U κ j' → ∀ U' ⊆ U, IsOpen U' → ∀ N' ≤ N, ∀ κ' ≥ κ, JetDensityInequalities C N' e' U' κ' j') ∧
  (0 ≤ κ → (∀ x ∈ U, ∃ U' j, x ∈ U' ∧ U' ⊆ U ∧ (∀ k, EqOn (j k) (j' k) U') ∧ JetDensityInequalities C N e' U' κ j) →
    JetDensityInequalities C N e' U κ j') ∧
  ∀ (ι : Type) (l : Ultrafilter ι) (e : ι → Frame) (j : ι → ℕ → RealFourSpace → ℝ), 0 ≤ κ → e'.IsSmoothOn U →
    TendstoSmoothLocally (l : Filter ι) U e e' → (∀ k, TendstoSmoothLocally (l : Filter ι) U (fun n => j n k) (j' k)) →
    (∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι), JetDensityInequalities C N (e n) (ball x ρ) κ (j n)) →
    JetDensityInequalities C N e' U κ j'

def HoleFillingInequality (u : RealFourSpace → ℝ) (z : RealFourSpace) (a b C θ : ℝ) : Prop :=
  ∀ a' b', a ≤ a' / 16 → a' ≤ b' → 16 * b' ≤ b → (∫ y in annulus z a' b', u y) ≤
    C * ((∫ y in annulus z (a' / 16) a', u y) + ∫ y in annulus z b' (16 * b'), u y) + C * b' ^ θ

def AnnulusJetDecay : Prop := ∀ (K κ C₁ θ : ℝ) (C : ℕ → ℝ → ℝ), 0 < θ → ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧
  ∀ k : ℕ, ∃ C' : ℝ, 0 < C' ∧ ∀ (e : Frame) (j : ℕ → RealFourSpace → ℝ) (z : RealFourSpace) (a b : ℝ), 0 < a → b ≤ 1 →
  FrameBoundedOn e (annulus z a b) 2 K → JetDensityInequalities C k e (annulus z a b) κ j → IntegrableOn (j 0) (annulus z a b) →
  (∫ y in annulus z a b, j 0 y) ≤ ε → HoleFillingInequality (j 0) z a b C₁ θ →
  ∀ y, 2 * a ≤ ‖y - z‖ → ‖y - z‖ ≤ b / 2 →
  j k y ≤ C' * ((a / ‖y - z‖) ^ δ + (‖y - z‖ / b) ^ δ) / ‖y - z‖ ^ (2 * k + 4)

def AnnulusCurvatureEnergyBoundByEndCurvature : Prop := ∀ (r s : ℕ) (K : ℝ), ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ (e : Frame) (A : GaugePotential r s)
  (z : RealFourSpace) (a b κ δ₁ δ₂ : ℝ), 0 < a → a ≤ b → δ₁ ≤ ε → δ₂ ≤ ε → e.IsSmoothOn (ball z (8 * b)) →
  FrameBoundedOn e (ball z (8 * b)) 0 K → ContDiffOn ℝ ∞ A (annulus z (a / 8) (8 * b)) →
  (∀ y ∈ annulus z (a / 4) (4 * b), ‖selfDualFieldStrength e A y‖ ≤ κ) →
  (∀ y ∈ annulus z (a / 8) (a / 2), ∀ i j, ‖fieldStrength e A y i j‖ ≤ δ₁ / a ^ 2) →
  (∀ y ∈ annulus z (2 * b) (8 * b), ∀ i j, ‖fieldStrength e A y i j‖ ≤ δ₂ / b ^ 2) →
  (∫ y in annulus z (a / 4) (4 * b), ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2) ≤ ε →
  (∫ y in annulus z (a / 4) (4 * b), ∑ i, ∑ j, ‖fieldStrength e A y i j‖ ^ 2) ≤
    C * (δ₁ ^ 2 + δ₂ ^ 2 + κ ^ 2 * b ^ 4)

def BoundedSectionEnergyEstimate : Prop := ∀ K : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ (W : Type) [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] (e : Frame) (Γ : Connection W) (ψ : RealFourSpace → W) (w : RealFourSpace → ℝ) (z : RealFourSpace) (b κ : ℝ)
  (S S' : Set RealFourSpace), 0 < b → 2 * b ≤ 1 →
  ((S = ball z b ∧ S' = ball z (2 * b)) ∨
    ∃ a, 0 < a ∧ 4 * a ≤ b ∧ S = annulus z a b ∧ S' = annulus z (a / 2) (2 * b)) →
  e.IsSmoothOn S' → FrameBoundedOn e S' 2 K → Γ.IsMetricOn S' → ContDiffOn ℝ ∞ ψ S' → IntegrableOn w S' →
  (∀ y ∈ S', ‖ψ y‖ ≤ κ ∧ ‖sumCovariantDerivSq e Γ ψ y‖ ≤ w y) →
  (∫ y in S, iteratedCovariantDerivNormSq e Γ 1 ψ y) ≤ C * (κ ^ 2 * b ^ 2 + κ * ∫ y in S', w y)

def AnnulusBarrierBound : Prop := ∀ K α : ℝ, 0 < α → α < 1 → ∃ ε b₀ C : ℝ, 0 < ε ∧ 0 < b₀ ∧ 0 < C ∧
  ∀ (e : Frame) (u : RealFourSpace → ℝ) (z : RealFourSpace) (a b B β M₁ M₂ : ℝ), 0 < a → a < b → b ≤ b₀ → 0 ≤ B →
  0 ≤ M₁ → 0 ≤ M₂ → α - 2 ≤ β → β ≤ -α → e.IsSmoothOn (ball z (2 * b)) →
  FrameBoundedOn e (ball z (2 * b)) 1 K → ContDiffOn ℝ ∞ u (annulus z (a / 2) (2 * b)) →
  (∀ y ∈ annulus z a b, B * ‖y - z‖ ^ β ≤ u y → -(ε * u y / ‖y - z‖ ^ 2) ≤ frameSumSecondDeriv e u y) →
  (∀ y, ‖y - z‖ = a → u y ≤ M₁) → (∀ y, ‖y - z‖ = b → u y ≤ M₂) →
  ∀ y ∈ annulus z a b, u y ≤
    C * (M₁ * (a / ‖y - z‖) ^ (2 - α) + M₂ * (b / ‖y - z‖) ^ α + B * ‖y - z‖ ^ β)

structure IsAnticommutingSymbol {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
    [InnerProductSpace ℝ W'] (γ : Fin 4 → (W →L[ℝ] W')) : Prop where
  inner_add_inner_swap_eq : ∀ i j v w, ⟪γ i v, γ j w⟫ + ⟪γ j v, γ i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0

def AnticommutingSymbolRefinedBound : Prop := ∀ (W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (γ : Fin 4 → (W →L[ℝ] W')), IsAnticommutingSymbol γ →
  ∀ (v : W) (w : Fin 4 → W),
    ∑ i, ⟪v, w i⟫ ^ 2 ≤ ‖v‖ ^ 2 * (4 / 5 * ∑ i, ‖w i‖ ^ 2 + 20 * ‖∑ i, γ i (w i)‖ ^ 2)

def AnnulusDecayEstimate : Prop := ∀ K : ℝ, ∃ ε b₀ C : ℝ, 0 < ε ∧ 0 < b₀ ∧ 0 < C ∧
  ∀ (W W' : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W'] (γ : Fin 4 → (W →L[ℝ] W')) (e : Frame) (Γ : Connection W) (χ : RealFourSpace → W)
  (z : RealFourSpace) (a b B δ m₁ m₂ : ℝ), IsAnticommutingSymbol γ → 0 < a → a < b → b ≤ b₀ → 0 ≤ B → 0 < δ → δ ≤ 1 →
  e.IsSmoothOn (ball z (2 * b)) → FrameBoundedOn e (ball z (2 * b)) 1 K →
  Γ.IsMetricOn (annulus z (a / 2) (2 * b)) → ContDiffOn ℝ ∞ χ (annulus z (a / 2) (2 * b)) →
  (∀ y ∈ annulus z a b, ‖covariantFirstOrderOperator e Γ γ χ y‖ ≤ ε * ‖χ y‖ / ‖y - z‖ + B * ‖y - z‖ ^ (δ - 3) ∧
    ‖sumCovariantDerivSq e Γ χ y‖ ≤ ε * ‖χ y‖ / ‖y - z‖ ^ 2 + ε * √(iteratedCovariantDerivNormSq e Γ 1 χ y) / ‖y - z‖ +
      B * ‖y - z‖ ^ (δ - 4)) →
  (∀ y, ‖y - z‖ = a → ‖χ y‖ ≤ m₁ / a ^ 2) → (∀ y, ‖y - z‖ = b → ‖χ y‖ ≤ m₂ / b ^ 2) →
  ∀ y ∈ annulus z a b, ‖χ y‖ ≤ C * (m₁ * (a / ‖y - z‖) ^ (1 / 4 : ℝ) +
    m₂ * (‖y - z‖ / b) ^ (7 / 4 : ℝ) + B * ‖y - z‖ ^ δ) / ‖y - z‖ ^ 2

end MonopoleEquations
