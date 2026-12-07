import MonopoleEquations.ConnectionsAndCurvature.FramesAndConnections
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory
noncomputable section
namespace MonopoleEquations

section
variable {A A' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'] [NormedSpace ℝ A']
def jetNormSq (k : ℕ) (f : RealFourSpace → A) (x : RealFourSpace) : ℝ := ∑ j ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ j f x‖ ^ 2
def integralJetNormSq (K : Set RealFourSpace) (k : ℕ) (f : RealFourSpace → A) : ℝ := ∫ x in K, jetNormSq k f x
structure CompactNesting (K K' U : Set RealFourSpace) : Prop where
  isCompact_inner : IsCompact K
  isCompact_outer : IsCompact K'
  isOpen : IsOpen U
  subset_interior : K ⊆ interior K'
  subset_open : K' ⊆ U
def firstOrderOp (a : RealFourSpace → (RealFourSpace →L[ℝ] A) →L[ℝ] A') (b : RealFourSpace → A →L[ℝ] A') (f : RealFourSpace → A) (x : RealFourSpace) : A' :=
  a x (fderiv ℝ f x) + b x (f x)
def convolve (ρ : RealFourSpace → ℝ) (f : RealFourSpace → A) (x : RealFourSpace) : A := ∫ y, ρ (x - y) • f y
structure IsMollifierProfile (ρ : RealFourSpace → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ ρ
  eq_zero_of_one_le_norm : ∀ x, 1 ≤ ‖x‖ → ρ x = 0
  nonneg : ∀ x, 0 ≤ ρ x
  apply_neg : ∀ x, ρ (-x) = ρ x
  integral_eq_one : ∫ x, ρ x = 1
def rescaledMollifier (ρ : RealFourSpace → ℝ) (n : ℕ) (x : RealFourSpace) : ℝ := ((n : ℝ) + 1) ^ 4 * ρ (((n : ℝ) + 1) • x)
end

def LocalJetEstimates : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (W'' : Type) [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W''],
  ∀ (K U : Set RealFourSpace) (k : ℕ), IsCompact K → IsOpen U → K ⊆ U →
  (∀ b : RealFourSpace → W →L[ℝ] W', ContDiffOn ℝ ∞ b U → ∃ C, ∀ f, ContDiffOn ℝ ∞ f U → ∀ x ∈ K,
    jetNormSq k (fun y => b y (f y)) x ≤ C * jetNormSq k f x) ∧
  (∀ (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W'), ContDiffOn ℝ ∞ a U → ContDiffOn ℝ ∞ b U →
    ∃ C, ∀ f, ContDiffOn ℝ ∞ f U → ∀ x ∈ K, jetNormSq k (firstOrderOp a b f) x ≤ C * jetNormSq (k + 1) f x) ∧
  (∀ b : RealFourSpace → W →L[ℝ] W' →L[ℝ] W'', ContDiffOn ℝ ∞ b U → ∃ C, ∀ f g, ContDiffOn ℝ ∞ f U →
    ContDiffOn ℝ ∞ g U → ∀ x ∈ K, jetNormSq k (fun y => b y (f y) (g y)) x ≤
      C * ∑ i ∈ Finset.range (k + 1), jetNormSq i f x * jetNormSq (k - i) g x) ∧
  (∀ (ψ : RealFourSpace → RealFourSpace) (U' : Set RealFourSpace), IsOpen U' → ContDiffOn ℝ ∞ ψ U → Set.MapsTo ψ U U' → ∃ C,
    ∀ f : RealFourSpace → W, ContDiffOn ℝ ∞ f U' → ∀ x ∈ K, jetNormSq k (f ∘ ψ) x ≤ C * jetNormSq k f (ψ x)) ∧
  (∀ f g : RealFourSpace → W, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U → ContinuousOn (jetNormSq k f) U ∧
    (∀ x ∈ U, jetNormSq k (f + g) x ≤ 2 * jetNormSq k f x + 2 * jetNormSq k g x) ∧
    integralJetNormSq K k (f + g) ≤ 2 * integralJetNormSq K k f + 2 * integralJetNormSq K k g ∧ 0 ≤ integralJetNormSq K k f ∧ integralJetNormSq K k f ≤ integralJetNormSq K (k + 1) f)

def CovariantJetNormEquivalent : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (K U : Set RealFourSpace) (k : ℕ) (e : Frame) (Γ : Connection W), IsCompact K → K ⊆ U →
  e.IsSmoothOn U → ContDiffOn ℝ ∞ Γ U → ∃ C, 0 < C ∧ ∀ f, ContDiffOn ℝ ∞ f U →
    (∀ j, ContDiffOn ℝ ∞ (iteratedCovariantDerivTensor e Γ j f) U) ∧ ∀ x ∈ K,
    ∑ j ∈ Finset.range (k + 1), ‖iteratedCovariantDerivTensor e Γ j f x‖ ^ 2 ≤ C * jetNormSq k f x ∧
    jetNormSq k f x ≤ C * ∑ j ∈ Finset.range (k + 1), ‖iteratedCovariantDerivTensor e Γ j f x‖ ^ 2

def FlatPointwiseJetBound : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (K K' U : Set RealFourSpace) (k : ℕ), CompactNesting K K' U → ∃ C, ∀ f : RealFourSpace → W,
  ContDiffOn ℝ ∞ f U → ∀ x ∈ K, jetNormSq k f x ≤ C * integralJetNormSq K' (k + 4) f

def FlatCompactJetEmbedding : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (K K' U : Set RealFourSpace) (k : ℕ) (f : ℕ → RealFourSpace → W) (C : ℝ), CompactNesting K K' U →
  (∀ n, ContDiffOn ℝ ∞ (f n) U) → (∀ n, integralJetNormSq K' (k + 1) (f n) ≤ C) →
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, integralJetNormSq K k (f (φ m) - f (φ n)) < ε

def FlatJetIntegralClosable : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (K K' U : Set RealFourSpace) (k : ℕ) (f : ℕ → RealFourSpace → W), CompactNesting K K' U →
  (∀ n, ContDiffOn ℝ ∞ (f n) U) → (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, integralJetNormSq K' (k + 1) (f m - f n) < ε) →
  Tendsto (fun n => integralJetNormSq K' k (f n)) atTop (𝓝 0) → Tendsto (fun n => integralJetNormSq K (k + 1) (f n)) atTop (𝓝 0)

def SmoothFunctionsComplete : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (U : Set RealFourSpace) (f : ℕ → RealFourSpace → W), IsOpen U → (∀ n, ContDiffOn ℝ ∞ (f n) U) →
  (∀ K k, IsCompact K → K ⊆ U → ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ K, jetNormSq k (f m - f n) x < ε) →
  ∃ g, ContDiffOn ℝ ∞ g U ∧ ∀ K k, IsCompact K → K ⊆ U → ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ x ∈ K,
    jetNormSq k (f n - g) x < ε

def EllipticEstimateCompactSupport : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (K U : Set RealFourSpace) (e : Frame) (γ : Fin 4 → W →L[ℝ] W'),
  IsCompact K → K ⊆ U → e.IsSmoothOn U →
  (∀ i j v w, ⟪γ i v, γ j w⟫ + ⟪γ j v, γ i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0) →
  ∃ C, ∀ f : RealFourSpace → W, ContDiff ℝ ∞ f → tsupport f ⊆ K →
    integralJetNormSq K 1 f ≤ C * ((∫ x in K, ‖∑ i, γ i (e.directionalDeriv i f x)‖ ^ 2) + integralJetNormSq K 0 f)

def InteriorEllipticEstimate : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (K K' U : Set RealFourSpace) (k : ℕ) (e : Frame) (γ : Fin 4 → W →L[ℝ] W')
  (b : RealFourSpace → W →L[ℝ] W'), CompactNesting K K' U → e.IsSmoothOn U → ContDiffOn ℝ ∞ b U →
  (∀ i j v w, ⟪γ i v, γ j w⟫ + ⟪γ j v, γ i w⟫ = if i = j then 2 * ⟪v, w⟫ else 0) →
  ∃ C, ∀ f : RealFourSpace → W, ContDiffOn ℝ ∞ f U →
    integralJetNormSq K (k + 1) f ≤ C * (integralJetNormSq K' k (fun x => ∑ i, γ i (e.directionalDeriv i f x) + b x (f x)) + integralJetNormSq K' k f)

def MollifierConvolutionEstimates : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (ρ : RealFourSpace → ℝ) (K : Set RealFourSpace), IsMollifierProfile ρ → IsCompact K →
  (∀ n (f : RealFourSpace → W), ContDiff ℝ ∞ f → tsupport f ⊆ K → ContDiff ℝ ∞ (convolve (rescaledMollifier ρ n) f) ∧
    tsupport (convolve (rescaledMollifier ρ n) f) ⊆ Metric.cthickening (1 / ((n : ℝ) + 1)) K) ∧
  (∀ k, ∃ C, ∀ n (f : RealFourSpace → W), ContDiff ℝ ∞ f → tsupport f ⊆ K →
    integralJetNormSq Set.univ k (convolve (rescaledMollifier ρ n) f) ≤ C * integralJetNormSq K k f) ∧
  (∀ n m, ∃ C, ∀ f : RealFourSpace → W, ContDiff ℝ ∞ f → tsupport f ⊆ K →
    integralJetNormSq Set.univ m (convolve (rescaledMollifier ρ n) f) ≤ C * integralJetNormSq K 0 f) ∧
  (∃ C, ∀ n (f : RealFourSpace → W), ContDiff ℝ ∞ f → tsupport f ⊆ K →
    integralJetNormSq Set.univ 0 (convolve (rescaledMollifier ρ n) f - f) ≤ C / ((n : ℝ) + 1) ^ 2 * integralJetNormSq K 1 f) ∧
  (∀ n (f g : RealFourSpace → W), ContDiff ℝ ∞ f → tsupport f ⊆ K → ContDiff ℝ ∞ g → tsupport g ⊆ K →
    ∫ x, ⟪convolve (rescaledMollifier ρ n) f x, g x⟫ = ∫ x, ⟪f x, convolve (rescaledMollifier ρ n) g x⟫)

def DerivCommutatorL2Estimate : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (ρ : RealFourSpace → ℝ) (K : Set RealFourSpace) (a : RealFourSpace → W →L[ℝ] W') (v : RealFourSpace),
  IsMollifierProfile ρ → IsCompact K → ContDiff ℝ ∞ a → HasCompactSupport a → ∃ C, ∀ n (f : RealFourSpace → W),
  ContDiff ℝ ∞ f → tsupport f ⊆ K →
  ∫ x, ‖a x (fderiv ℝ (convolve (rescaledMollifier ρ n) f) x v) - convolve (rescaledMollifier ρ n) (fun y => a y (fderiv ℝ f y v)) x‖ ^ 2
    ≤ C * integralJetNormSq K 0 f

def FirstOrderCommutatorEstimate : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (ρ : RealFourSpace → ℝ) (K : Set RealFourSpace) (k : ℕ)
  (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W'), IsMollifierProfile ρ → IsCompact K → ContDiff ℝ ∞ a →
  HasCompactSupport a → ContDiff ℝ ∞ b → HasCompactSupport b → ∃ C, ∀ n (f : RealFourSpace → W),
  ContDiff ℝ ∞ f → tsupport f ⊆ K →
  integralJetNormSq Set.univ k (firstOrderOp a b (convolve (rescaledMollifier ρ n) f) - convolve (rescaledMollifier ρ n) (firstOrderOp a b f)) ≤ C * integralJetNormSq K k f
end MonopoleEquations
