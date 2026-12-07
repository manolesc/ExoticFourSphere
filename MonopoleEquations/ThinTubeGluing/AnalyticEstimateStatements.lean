import MonopoleEquations.SectionSpacesAndFibreAlgebras.FlatJetNormEstimates
import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Set Metric
noncomputable section
namespace MonopoleEquations

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

def SatisfiesAnticommutationRelations (γ : Fin 4 → W →L[ℝ] W') : Prop :=
  ∀ i j v w, ⟪γ i v, γ j w⟫ + ⟪γ j v, γ i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0

def symbolFrameOperator (e : Frame) (γ : Fin 4 → W →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W') (f : RealFourSpace → W) (x : RealFourSpace) : W' :=
  ∑ i, γ i (e.directionalDeriv i f x) + b x (f x)
end

def JetNormProductEstimate : Prop :=
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (W'' : Type) [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W''],
  ∀ (K K' U : Set RealFourSpace) (k : ℕ) (b : RealFourSpace → W →L[ℝ] W' →L[ℝ] W''),
  CompactNesting K K' U → 8 ≤ k → ContDiffOn ℝ ∞ b U → ∃ C, 0 ≤ C ∧ ∀ f g, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
    integralJetNormSq K k (fun x => b x (f x) (g x)) ≤ C * integralJetNormSq K' k f * integralJetNormSq K' k g

def JetNormCompositionEstimate : Prop :=
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (K K' U : Set RealFourSpace) (k : ℕ) (ρ : ℝ) (n : RealFourSpace × W → W'), CompactNesting K K' U →
  8 ≤ k → 0 < ρ → ContDiffOn ℝ ∞ n (U ×ˢ ball 0 ρ) → (∀ x ∈ U, n (x, 0) = 0) →
  ∃ η > 0, ∃ C, 0 ≤ C ∧ ∀ f : RealFourSpace → W, ContDiffOn ℝ ∞ f U → integralJetNormSq K' k f ≤ η →
    (∀ x ∈ K, ‖f x‖ < ρ / 2) ∧ integralJetNormSq K k (fun x => n (x, f x)) ≤ C * integralJetNormSq K' k f ∧
    ((∀ x ∈ U, fderiv ℝ (fun w => n (x, w)) 0 = 0) → integralJetNormSq K k (fun x => n (x, f x)) ≤ C * integralJetNormSq K' k f ^ 2)

def PerturbedInteriorEstimate : Prop :=
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (K K' U : Set RealFourSpace) (k : ℕ) (e : Frame) (γ : Fin 4 → W →L[ℝ] W')
  (b : RealFourSpace → W →L[ℝ] W'), CompactNesting K K' U → e.IsSmoothOn U → ContDiffOn ℝ ∞ b U → SatisfiesAnticommutationRelations γ →
  ∃ θ > 0, ∃ C, 0 ≤ C ∧ ∀ (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (b' : RealFourSpace → W →L[ℝ] W'), ContDiffOn ℝ ∞ a U →
    ContDiffOn ℝ ∞ b' U → (∀ x ∈ K', jetNormSq k a x ≤ θ ∧ jetNormSq k b' x ≤ 1) → ∀ f, ContDiffOn ℝ ∞ f U →
    integralJetNormSq K (k + 1) f ≤ C * (integralJetNormSq K' k (fun x => symbolFrameOperator e γ b f x - firstOrderOp a b' f x) + integralJetNormSq K' 0 f)

def RegularityOfApproximateSolutionLimits : Prop :=
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (U : Set RealFourSpace) (e : Frame) (γ : Fin 4 → W →L[ℝ] W')
  (b : RealFourSpace → W →L[ℝ] W') (f : ℕ → RealFourSpace → W), e.IsSmoothOn U → ContDiffOn ℝ ∞ b U → SatisfiesAnticommutationRelations γ →
  (∀ K, IsCompact K → K ⊆ U → ∃ V C, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧
    (∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) V ∧ integralJetNormSq K 0 (f n) ≤ C) ∧
    Tendsto (fun n => integralJetNormSq K 0 (symbolFrameOperator e γ b (f n))) atTop (𝓝 0)) →
  ∃ (φ : ℕ → ℕ) (g : RealFourSpace → W), StrictMono φ ∧ ContDiffOn ℝ ∞ g U ∧ (∀ x ∈ U, symbolFrameOperator e γ b g x = 0) ∧
    ∀ K, IsCompact K → K ⊆ U → Tendsto (fun n => integralJetNormSq K 0 (f (φ n) - g)) atTop (𝓝 0)

def CovariantCoercivityEstimate : Prop :=
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (K K' U O : Set RealFourSpace) (k : ℕ) (e : Frame) (Γ : Connection W)
  (b : RealFourSpace → W →L[ℝ] W'), CompactNesting K K' U → Convex ℝ K' → e.IsSmoothOn U → ContDiffOn ℝ ∞ Γ U →
  (∀ x ∈ U, ∀ i v, ⟪Γ x i v, v⟫ = 0) → ContDiffOn ℝ ∞ b U → IsOpen O → O.Nonempty → O ⊆ K' →
  (∀ x ∈ O, Function.Injective (b x)) →
  ∃ C, 0 ≤ C ∧ ∀ ξ : RealFourSpace → W, ContDiffOn ℝ ∞ ξ U →
    integralJetNormSq K (k + 1) ξ ≤ C * (integralJetNormSq K' k (covariantDeriv e Γ ξ) + integralJetNormSq K' 0 fun x => b x (ξ x))

def LocallyConstantCocycleIsCoboundary : Prop := ∀ (X Γ ι : Type) [TopologicalSpace X] [SimplyConnectedSpace X]
  [LocallyPathConnectedSpace X] [Group Γ] (U : ι → Set X) (γ : ι → ι → X → Γ), (∀ i, IsOpen (U i)) →
  (∀ p, ∃ i, p ∈ U i) → (∀ i j, ∀ p ∈ U i ∩ U j, ∀ᶠ q in 𝓝 p, γ i j q = γ i j p) →
  (∀ i j k, ∀ p ∈ U i ∩ U j ∩ U k, γ i j p * γ j k p = γ i k p) →
  ∃ η : ι → X → Γ, (∀ i, ∀ p ∈ U i, ∀ᶠ q in 𝓝 p, η i q = η i p) ∧
    ∀ i j, ∀ p ∈ U i ∩ U j, γ i j p * η j p = η i p

def AlmostStabilizingGaugeEstimate : Prop := ∀ (r s : ℕ) (K U : Set RealFourSpace) (k : ℕ) (e : Frame) (A : GaugePotential r s), IsCompact K →
  Convex ℝ K → K ⊆ U → e.IsSmoothOn U → ContDiffOn ℝ ∞ A U →
  ∃ C, 0 ≤ C ∧ ∀ (V : Set RealFourSpace) (g : RealFourSpace → GaugeAmbientAlgebra r s) (γ : GaugeAmbientAlgebra r s) (x₀ : RealFourSpace) (η : ℝ), IsOpen V → K ⊆ V → V ⊆ U →
    IsSmoothUnitaryOn g V → (∀ h, γ * h = h * γ) → x₀ ∈ K → ‖g x₀ - γ‖ ≤ η → η ≤ 1 →
    (∀ x ∈ K, ∀ j ≤ k, ‖iteratedFDeriv ℝ j (fun y => gaugeTransform e g A y - A y) x‖ ≤ η) →
    ∀ x ∈ K, ∀ j ≤ k + 1, ‖iteratedFDeriv ℝ j (fun y => g y - γ) x‖ ≤ C * η

def GaugeTransformLimitRegularity : Prop := ∀ (r s : ℕ) (U : Set RealFourSpace) (e : Frame) (A A' : GaugePotential r s) (g : ℕ → RealFourSpace → GaugeAmbientAlgebra r s),
  e.IsSmoothOn U → ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ A' U → (∀ n, IsSmoothUnitaryOn (g n) U) →
  TendstoUniformlyOn (fun n => gaugeTransform e (g n) A) A' atTop U →
  ∃ (φ : ℕ → ℕ) (h : RealFourSpace → GaugeAmbientAlgebra r s), StrictMono φ ∧ IsSmoothUnitaryOn h U ∧ EqOn (gaugeTransform e h A) A' U ∧
    TendstoLocallyUniformlyOn (fun n => g (φ n)) h atTop U

end MonopoleEquations
