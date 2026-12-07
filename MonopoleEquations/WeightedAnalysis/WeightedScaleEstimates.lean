import MonopoleEquations.WeightedAnalysis.WeightedPuncturedPlane
open scoped Topology RealInnerProductSpace ContDiff
open Filter MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
open WeightedPuncturedPlane

def ScaleFunctionsProperties : Prop := ContDiff ℝ ∞ diskCutoff ∧ (∀ z, 0 ≤ diskCutoff z ∧ diskCutoff z ≤ 1 ∧ (‖z‖ ≤ 1 / 2 → diskCutoff z = 1) ∧ (1 ≤ ‖z‖ → diskCutoff z = 0)) ∧
  (∀ z, 0 < lengthScale z ∧ lengthScale z ≤ 1 ∧ 1 ≤ slowWeight z ∧ diskCutoff (-z) = diskCutoff z ∧ lengthScale (-z) = lengthScale z ∧ slowWeight (-z) = slowWeight z ∧
    (1 ≤ ‖z‖ → lengthScale z = 1 ∧ ‖z‖ ≤ slowWeight z ∧ slowWeight z ≤ 1 + ‖z‖)) ∧
  (∀ z ∈ originComplement, lengthScale z ≤ 2 * ‖z‖ ∧ min ‖z‖ 1 ≤ lengthScale z ∧ (‖z‖ ≤ 1 / 2 → lengthScale z = ‖z‖ ∧
    1 - Real.log ‖z‖ ≤ slowWeight z ∧ slowWeight z ≤ 2 - Real.log ‖z‖)) ∧
  (∃ C, ∀ z ∈ originComplement, ∀ w, ‖w - z‖ ≤ lengthScale z / 4 → w ∈ originComplement ∧ lengthScale w ≤ C * lengthScale z ∧ lengthScale z ≤ C * lengthScale w ∧
    slowWeight w ≤ C * slowWeight z ∧ slowWeight z ≤ C * slowWeight w) ∧
  IsWeight lengthScale ∧ IsWeight slowWeight ∧ IsScaledDerivBounded 0 (fun z => fderiv ℝ lengthScale z) ∧ IsScaledDerivBounded 0 (fun z => lengthScale z • fderiv ℝ slowWeight z) ∧
  (∀ R, IsCompact {z | z ∈ originComplement ∧ slowWeight z ≤ R}) ∧ Integrable (fun z => slowWeight z ^ (-4 : ℝ) / lengthScale z ^ 2) ∧
  (∀ a > (0 : ℝ), ∀ p : ℝ, ∃ C, ∀ z ∈ originComplement, ‖z‖ ≤ 1 → ‖z‖ ^ a ≤ C * slowWeight z ^ p) ∧
  IsScaledDerivBounded 0 (fun z : ℂ => z.re / ‖z‖) ∧ IsScaledDerivBounded 0 (fun z : ℂ => z.im / ‖z‖)

def ScaledJetCalculus : Prop := ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A],
  ∀ (A' : Type) [NormedAddCommGroup A'] [NormedSpace ℝ A'],
  ∀ (A'' : Type) [NormedAddCommGroup A''] [NormedSpace ℝ A''], ∀ k : ℕ,
  (∀ f : ℂ → A, ContDiffOn ℝ ∞ f originComplement → ContinuousOn (scaledJetNormSq k f) originComplement ∧ ∀ z, 0 ≤ scaledJetNormSq k f z ∧
    scaledJetNormSq k f z ≤ scaledJetNormSq (k + 1) f z ∧ scaledJetNormSq 0 f z = ‖f z‖ ^ 2) ∧
  (∀ f g : ℂ → A, ∀ z, f =ᶠ[𝓝 z] g → scaledJetNormSq k f z = scaledJetNormSq k g z) ∧
  (∀ (f : ℂ → A) z, scaledJetNormSq k (fun w => f (-w)) z = scaledJetNormSq k f (-z)) ∧
  (∀ L : A →L[ℝ] A' →L[ℝ] A'', ∃ C, ∀ (f : ℂ → A) (g : ℂ → A'), ContDiffOn ℝ ∞ f originComplement → ContDiffOn ℝ ∞ g originComplement →
    ∀ z ∈ originComplement, scaledJetNormSq k (fun w => L (f w) (g w)) z ≤ C * ∑ i ∈ Finset.range (k + 1), scaledJetNormSq i f z * scaledJetNormSq (k - i) g z) ∧
  (∀ L : A →L[ℝ] A', ∀ f : ℂ → A, ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement,
    scaledJetNormSq k (fun w => L (f w)) z ≤ ‖L‖ ^ 2 * scaledJetNormSq k f z) ∧
  (∃ C, ∀ f : ℂ → A, ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement,
    scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ f w) z ≤ C * scaledJetNormSq (k + 1) f z ∧
    (∀ i, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ f w (coordDirection i)) z ≤ C * scaledJetNormSq (k + 1) f z) ∧
    scaledJetNormSq (k + 1) f z ≤ C * (‖f z‖ ^ 2 + ∑ i, scaledJetNormSq k (fun w => lengthScale w • fderiv ℝ f w (coordDirection i)) z)) ∧
  (∀ m, IsWeight m → ∃ C, ∀ f : ℂ → A, ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement,
    scaledJetNormSq k (fun w => m w • f w) z ≤ C * m z ^ 2 * scaledJetNormSq k f z ∧ m z ^ 2 * scaledJetNormSq k f z ≤ C * scaledJetNormSq k (fun w => m w • f w) z)

def WeightClassProperties : Prop := IsWeight (fun _ => 1) ∧ (∀ m m', IsWeight m → IsWeight m' → IsWeight fun z => m z * m' z) ∧
  (∀ m (a : ℝ), IsWeight m → IsWeight fun z => m z ^ a) ∧ (∀ m, IsWeight m → IsWeight fun z => (m z)⁻¹) ∧
  (∀ m (p C : ℝ), IsWeight m → (∀ z ∈ originComplement, m z ≤ C * slowWeight z ^ p) → IsScaledDerivBounded p m) ∧
  (∀ m, IsWeight m → ∀ i, IsScaledDerivBounded 0 fun z => lengthScale z * fderiv ℝ m z (coordDirection i) / m z) ∧
  IsWeight (fun z => Real.cosh z.re) ∧ IsWeight (fun z => Real.cosh z.im) ∧ IsWeight (fun z => lengthScale (2 * z)) ∧
  IsScaledDerivBounded 0 (fun z => Real.tanh z.re) ∧ IsScaledDerivBounded 0 (fun z => Real.tanh z.im) ∧
  (∀ m, IsWeight m → IsWeightFamily fun _ => m) ∧ (∀ m m', IsWeightFamily m → IsWeightFamily m' → IsWeightFamily fun t z => m t z * m' t z) ∧
  (∀ m, IsWeightFamily m → ∀ t, IsWeight (m t)) ∧
  (∀ a : ℝ → ℝ, ContDiff ℝ ∞ a → IsWeightFamily (fun t z => lengthScale z ^ a t) ∧ IsWeightFamily fun t z => lengthScale (2 * z) ^ a t) ∧
  (∀ (m : ℝ → ℂ → ℝ) (m₀ : ℂ → ℝ) (p : ℝ), IsWeightFamily m → (∀ z ∈ originComplement, 0 < m₀ z) → (∀ T, ∃ C, ∀ t, |t| ≤ T → ∀ z ∈ originComplement, m t z ≤ C * m₀ z) →
    (∀ q : ℝ, ∃ C, ∀ z ∈ originComplement, ‖z‖ ≤ 1 → m₀ z ≤ C * slowWeight z ^ q) → (∃ C, ∀ z ∈ originComplement, m₀ z ≤ C * slowWeight z ^ p) →
    (∀ t t', ∀ z, 1 ≤ ‖z‖ → m t z = m t' z) → IsScaledDerivBoundedFamily p m)

def ScaledDerivBoundedCalculus : Prop := ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A],
  ∀ (A' : Type) [NormedAddCommGroup A'] [NormedSpace ℝ A'],
  ∀ (A'' : Type) [NormedAddCommGroup A''] [NormedSpace ℝ A''],
  (∀ c : A, IsScaledDerivBounded 0 fun _ => c) ∧ (∀ p q (f : ℂ → A), p ≤ q → IsScaledDerivBounded p f → IsScaledDerivBounded q f) ∧
  (∀ p (f g : ℂ → A), IsScaledDerivBounded p f → Set.EqOn f g originComplement → IsScaledDerivBounded p g) ∧
  (∀ p (f : ℂ → A), IsScaledDerivBounded p f → IsScaledDerivBounded p (fun z => f (-z)) ∧ (∃ C, ∀ z ∈ originComplement, ‖f z‖ ≤ C * slowWeight z ^ p) ∧
    IsScaledDerivBounded p (fun z => lengthScale z • fderiv ℝ f z) ∧ (∀ q : ℝ, IsScaledDerivBounded (q + p) fun z => slowWeight z ^ q • f z) ∧
    ∀ q k, q + p ≤ -2 → Integrable (weightedNormIntegrand q k f)) ∧
  (∀ (L : A →L[ℝ] A') p (f : ℂ → A), IsScaledDerivBounded p f → IsScaledDerivBounded p fun z => L (f z)) ∧
  (∀ (L : A →L[ℝ] A' →L[ℝ] A'') p q (f : ℂ → A) (g : ℂ → A'), IsScaledDerivBounded p f → IsScaledDerivBounded q g →
    IsScaledDerivBounded (p + q) fun z => L (f z) (g z)) ∧
  (∀ p (f : ℂ → A) (g : ℂ → A'), IsScaledDerivBounded p f → IsScaledDerivBounded p g → IsScaledDerivBounded p fun z => (f z, g z)) ∧
  (∀ (f : ℂ → A) (R : ℝ), ContDiffOn ℝ ∞ f originComplement → (∀ z ∈ originComplement, R < slowWeight z → f z = 0) → IsRapidlyDecaying f) ∧
  (∀ (f : ℂ → A) (G : A → A'), FiniteDimensional ℝ A → ContDiff ℝ ∞ G → IsScaledDerivBounded 0 f → IsScaledDerivBounded 0 (G ∘ f)) ∧
  (∀ (f : ℂ → A) (p : ℝ) (O O' : Set ℂ) (g g' : ℂ → A), ContDiffOn ℝ ∞ f originComplement → IsOpen O → IsOpen O' →
    (∃ R, ∀ z ∈ originComplement, R < slowWeight z → z ∈ O ∪ O') → Set.EqOn f g O → Set.EqOn f g' O' → IsScaledDerivBounded p g → IsScaledDerivBounded p g' →
    IsScaledDerivBounded p f) ∧
  (∀ p (f : ℂ → A), IsScaledDerivBounded p f → IsScaledDerivBoundedFamily p fun _ => f) ∧ (∀ p (β : ℝ → ℂ → A), IsScaledDerivBoundedFamily p β → (∀ t, IsScaledDerivBounded p (β t)) ∧
    (∀ q, p ≤ q → IsScaledDerivBoundedFamily q β) ∧ IsScaledDerivBoundedFamily p (fun t z => lengthScale z • fderiv ℝ (β t) z) ∧
    (∀ L : A →L[ℝ] A', IsScaledDerivBoundedFamily p fun t z => L (β t z)) ∧ (∀ β', IsScaledDerivBoundedFamily p β' → IsScaledDerivBoundedFamily p fun t z => β t z + β' t z) ∧
    (∀ β' : ℝ → ℂ → A, (∀ t, Set.EqOn (β t) (β' t) originComplement) → IsScaledDerivBoundedFamily p β') ∧
    ∀ (L : A →L[ℝ] A' →L[ℝ] A'') q (β' : ℝ → ℂ → A'), IsScaledDerivBoundedFamily q β' → IsScaledDerivBoundedFamily (p + q) fun t z => L (β t z) (β' t z)) ∧
  (∀ a : ℝ → A, ContDiff ℝ ∞ a → IsScaledDerivBoundedFamily 0 fun t _ => a t) ∧
  ∀ (β : ℝ → ℂ → A) (R p : ℝ), ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => β q.1 q.2) (Set.univ ×ˢ originComplement) →
    (∀ t, ∀ z ∈ originComplement, R < slowWeight z → β t z = 0) → IsScaledDerivBoundedFamily p β

def CutoffProperties : Prop := (∀ n, ContDiff ℝ ∞ (exhaustionCutoff n) ∧ HasCompactSupport (exhaustionCutoff n) ∧ tsupport (exhaustionCutoff n) ⊆ originComplement ∧
    ∀ z, 0 ≤ exhaustionCutoff n z ∧ exhaustionCutoff n z ≤ 1 ∧ exhaustionCutoff n (-z) = exhaustionCutoff n z ∧ (z ∈ originComplement → slowWeight z ≤ n + 1 → exhaustionCutoff n z = 1) ∧
      (2 * (n + 1) ≤ slowWeight z → exhaustionCutoff n z = 0)) ∧
  (∀ k, ∃ C, ∀ n, ∀ z ∈ originComplement, scaledJetNormSq k (exhaustionCutoff n) z ≤ C ∧
    ∀ i, scaledJetNormSq k (fun w => slowWeight w * lengthScale w * fderiv ℝ (exhaustionCutoff n) w (coordDirection i)) z ≤ C) ∧
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
    ∀ (σ : W →L[ℝ] W) (f : ℂ → W), ContDiffOn ℝ ∞ f originComplement → (∀ z ∈ originComplement, f z = σ (f (-z))) →
    (∀ n, (fun z => exhaustionCutoff n z • f z) ∈ rapidEquivariantSubmodule σ) ∧ ∀ p k, Integrable (weightedNormIntegrand p k f) →
      Tendsto (fun n => weightedNormSq p k fun z => f z - exhaustionCutoff n z • f z) atTop (𝓝 0)

def IntegralDerivVanishes : Prop := (∀ (g : ℂ → ℝ) (v : ℂ), IsRapidlyDecaying (fun z => lengthScale z * g z) →
    Integrable (fun z => fderiv ℝ g z v) ∧ ∫ z, fderiv ℝ g z v = 0) ∧
  ∀ (g : ℂ → ℝ), IsRapidlyDecaying g → (∀ z, 1 / 2 ≤ ‖z‖ → g z = 0) →
    ∫ z, fderiv ℝ g z z / ‖z‖ ^ 2 = 0 ∧ ∫ z, fderiv ℝ g z (Complex.I * z) / ‖z‖ ^ 2 = 0

def LocalToGlobalWeightedEstimate : Prop := ∀ p : ℝ, ∃ C, ∀ F G : ℂ → ℝ, ContinuousOn F originComplement → ContinuousOn G originComplement →
  (∀ z ∈ originComplement, 0 ≤ F z ∧ 0 ≤ G z) → Integrable (fun z => slowWeight z ^ p * G z / lengthScale z ^ 2) →
  (∀ z ∈ originComplement, ∫ w in ball z (lengthScale z / 16), F w ≤ ∫ w in ball z (lengthScale z / 8), G w) →
  Integrable (fun z => slowWeight z ^ p * F z / lengthScale z ^ 2) ∧
    ∫ z, slowWeight z ^ p * F z / lengthScale z ^ 2 ≤ C * ∫ z, slowWeight z ^ p * G z / lengthScale z ^ 2

def ScaledJetPointwiseBound : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ k : ℕ, (∃ C, ∀ f : ℂ → W, ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement,
    scaledJetNormSq k f z ≤ C * ∫ w in ball z (lengthScale z / 8), scaledJetNormSq (k + 4) f w / lengthScale w ^ 2) ∧
  ∀ p : ℝ, ∃ C, ∀ f : ℂ → W, ContDiffOn ℝ ∞ f originComplement → Integrable (weightedNormIntegrand p (k + 4) f) → ∀ z ∈ originComplement,
    slowWeight z ^ (2 * p) * scaledJetNormSq k f z ≤ C * weightedNormSq p (k + 4) f

def ScaledInteriorEstimate : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (γ : Fin 2 → W →L[ℝ] W') (k : ℕ), IsOrthonormalAnticommuting γ → ∃ C, ∀ f : ℂ → W,
  ContDiffOn ℝ ∞ f originComplement → ∀ z ∈ originComplement, ∫ w in ball z (lengthScale z / 16), scaledJetNormSq (k + 1) f w ≤
    C * ∫ w in ball z (lengthScale z / 8), (scaledJetNormSq k (firstOrderOperator γ 0 f) w + scaledJetNormSq k f w)

def LocalCompactEmbeddingAndLimits : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ f : ℕ → ℂ → W, (∀ n, ContDiffOn ℝ ∞ (f n) originComplement) →
  (∀ (k : ℕ) (R C : ℝ), (∀ n, ∫ z in {z | z ∈ originComplement ∧ slowWeight z ≤ R + 1}, scaledJetNormSq (k + 1) (f n) z ≤ C) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ∫ z in {z | z ∈ originComplement ∧ slowWeight z ≤ R}, scaledJetNormSq k (f (φ m) - f (φ n)) z < ε) ∧
  (∀ (k : ℕ) (R : ℝ), (∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ∫ z in {z | z ∈ originComplement ∧ slowWeight z ≤ R + 1}, scaledJetNormSq (k + 1) (f m - f n) z < ε) →
    Tendsto (fun n => ∫ z in {z | z ∈ originComplement ∧ slowWeight z ≤ R + 1}, scaledJetNormSq k (f n) z) atTop (𝓝 0) →
    Tendsto (fun n => ∫ z in {z | z ∈ originComplement ∧ slowWeight z ≤ R}, scaledJetNormSq (k + 1) (f n) z) atTop (𝓝 0)) ∧
  ((∀ (k : ℕ) (R : ℝ), ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ∀ z ∈ originComplement, slowWeight z ≤ R → scaledJetNormSq k (f m - f n) z < ε) →
    ∃ g, ContDiffOn ℝ ∞ g originComplement ∧ ∀ (k : ℕ), ∀ z ∈ originComplement, Tendsto (fun n => scaledJetNormSq k (f n - g) z) atTop (𝓝 0))

def ExistsStandardScale : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ σ : W →L[ℝ] W, ∃ s : InnerProductScale (rapidEquivariantSubmodule σ), IsStandardScale s

def StandardScaleCompactInjective : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (σ : W →L[ℝ] W) (s : InnerProductScale (rapidEquivariantSubmodule σ)), IsStandardScale s → s.HasCompactEmbedding ∧ s.HasInjectiveInclusion

def StandardScaleComplete : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (σ : W →L[ℝ] W) (s : InnerProductScale (rapidEquivariantSubmodule σ)), IsStandardScale s → s.IsCompleteAllLevels

def StandardScaleOperatorBounds : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (σ : W →L[ℝ] W) (s : InnerProductScale (rapidEquivariantSubmodule σ)), IsStandardScale s →
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (σ' : W' →L[ℝ] W') (s' : InnerProductScale (rapidEquivariantSubmodule σ')), IsStandardScale s' →
  (∀ u v : rapidEquivariantSubmodule σ, Set.EqOn u.1 v.1 originComplement → u = v) ∧
  (∀ f : ℂ → W, IsRapidlyDecaying f → (∀ z ∈ originComplement, f z = σ (f (-z))) → ∃ u : rapidEquivariantSubmodule σ, Set.EqOn u.1 f originComplement) ∧
  (∀ p (B : ℂ → W →L[ℝ] W'), IsScaledDerivBounded p B → (∀ z ∈ originComplement, B z ∘L σ = σ' ∘L B (-z)) →
    ∃ K : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ', RepresentsMultiplication K B) ∧
  (∀ (γ : Fin 2 → W →L[ℝ] W') (B : ℂ → W →L[ℝ] W'), IsScaledDerivBounded 0 B → (∀ i, γ i ∘L σ = -σ' ∘L γ i) →
    (∀ z ∈ originComplement, B z ∘L σ = σ' ∘L B (-z)) → ∃ P : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ', RepresentsFirstOrderOperator P γ B) ∧
  (∀ (K : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ') B (d : ℕ), RepresentsMultiplication K B → IsScaledDerivBounded d B → ∀ k, s.IsBoundedLinear s' (k + d) k K) ∧
  (∀ (P : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ') γ B, RepresentsFirstOrderOperator P γ B → IsScaledDerivBounded 0 B → ∀ k, s.IsBoundedLinear s' (k + 1) k P) ∧
  (∀ (K : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ') (Ks : rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ) B Bs, RepresentsMultiplication K B → RepresentsMultiplication Ks Bs → IsScaledDerivBounded 0 B → IsScaledDerivBounded 0 Bs →
    (∀ z ∈ originComplement, IsAdjointPair (B z) (Bs z)) → InnerProductScale.IsOrderZeroWithAdjoint s s' K Ks) ∧
  ∀ (P : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ') (Ps : rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ) γ γs B Bs, IsScaledDerivBounded 0 B → IsScaledDerivBounded 0 Bs →
    (∀ i, IsAdjointPair (γ i) (γs i)) → (∀ z ∈ originComplement, IsAdjointPair (B z) (Bs z)) → RepresentsFirstOrderOperator P γ B →
    RepresentsFirstOrderOperator Ps (fun i => -γs i) (adjointZerothOrderTerm γs Bs) → IsScaledDerivBounded 0 (adjointZerothOrderTerm γs Bs) ∧ ∀ u v, s'.innerForm 0 (P u) v = s.innerForm 0 u (Ps v)

def StandardScaleBilinearBounds : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (σ : W →L[ℝ] W) (s : InnerProductScale (rapidEquivariantSubmodule σ)), IsStandardScale s →
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (σ' : W' →L[ℝ] W') (s' : InnerProductScale (rapidEquivariantSubmodule σ')), IsStandardScale s' →
  ∀ (W'' : Type) [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W''],
  ∀ (σ'' : W'' →L[ℝ] W'') (s'' : InnerProductScale (rapidEquivariantSubmodule σ'')), IsStandardScale s'' →
  ∀ β : ℂ → W →L[ℝ] W' →L[ℝ] W'',
  (∀ p, IsScaledDerivBounded p β → (∀ z ∈ originComplement, ∀ v w, β z (σ v) (σ' w) = σ'' (β (-z) v w)) →
    ∃ Q : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ'', RepresentsBilinearMultiplication Q β) ∧
  ∀ Q : rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ'', RepresentsBilinearMultiplication Q β → IsScaledDerivBounded 7 β → s.IsTameBilinear s' s'' Q

def StandardScaleSmoothOperatorPaths : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (σ : W →L[ℝ] W) (s : InnerProductScale (rapidEquivariantSubmodule σ)), IsStandardScale s →
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (σ' : W' →L[ℝ] W') (s' : InnerProductScale (rapidEquivariantSubmodule σ')), IsStandardScale s' →
  ∀ (P : ℝ → rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ') (B : ℝ → ℂ → W →L[ℝ] W'),
  (∀ d : ℕ, IsScaledDerivBoundedFamily d B → (∀ t, RepresentsMultiplication (P t) (B t)) → ∀ k, ContDiff ℝ ∞ fun t => s.continuousExtension s' (k + d) k (P t)) ∧
  ∀ γ, IsScaledDerivBoundedFamily 0 B → (∀ t, RepresentsFirstOrderOperator (P t) γ (B t)) → s.IsSmoothFirstOrderPath s' P

def StandardScaleSmoothBilinearPaths : Prop := ∀ (W'' : Type) [NormedAddCommGroup W''] [InnerProductSpace ℝ W''] [FiniteDimensional ℝ W''],
  ∀ (σ'' : W'' →L[ℝ] W'') (s'' : InnerProductScale (rapidEquivariantSubmodule σ'')), IsStandardScale s'' →
  (∀ f : ℝ → rapidEquivariantSubmodule σ'', (∀ p, IsScaledDerivBoundedFamily p fun t => (f t).1) → ∀ k, ContDiff ℝ ∞ fun t => s''.toCompletedLevel k (f t)) ∧
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (σ : W →L[ℝ] W) (s : InnerProductScale (rapidEquivariantSubmodule σ)), IsStandardScale s →
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (σ' : W' →L[ℝ] W') (s' : InnerProductScale (rapidEquivariantSubmodule σ')), IsStandardScale s' →
  ∀ (Q : ℝ → rapidEquivariantSubmodule σ →ₗ[ℝ] rapidEquivariantSubmodule σ' →ₗ[ℝ] rapidEquivariantSubmodule σ'') (β : ℝ → ℂ → W →L[ℝ] W' →L[ℝ] W''),
    IsScaledDerivBoundedFamily 7 β → (∀ t, RepresentsBilinearMultiplication (Q t) (β t)) → ∀ m j, 7 ≤ m → j ≤ m →
      ContDiff ℝ ∞ fun t => s.bilinearExtension s' s'' m j j (Q t)

def StandardScaleEvaluation : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (σ : W →L[ℝ] W) (s : InnerProductScale (rapidEquivariantSubmodule σ)), IsStandardScale s →
  ∀ m : ℕ, 4 ≤ m → (∀ z ∈ originComplement, ∀ u, evalAt s m z (s.toCompletedLevel m u) = u.1 z) ∧
  (∃ C, ∀ z ∈ originComplement, ‖evalAt s m z‖ ≤ C * slowWeight z ^ (-(m : ℝ))) ∧
  (∀ y : s.CompletedLevel m, (∀ z ∈ originComplement, evalAt s m z y = 0) → y = 0) ∧ (∀ y : s.CompletedLevel m, ContinuousOn (fun z => evalAt s m z y) originComplement) ∧
  ∀ m', m ≤ m' → ∀ z ∈ originComplement, ∀ y, evalAt s m z (s.inclusion m' m y) = evalAt s m' z y

end MonopoleEquations
