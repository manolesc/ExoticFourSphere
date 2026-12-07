import MonopoleEquations.BubblingCompactness.ScaleWeightedJetBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

def UniformContDiffBoundClosure : Prop := ∀ (ι E W W' W'' : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  [NormedAddCommGroup W''] [NormedSpace ℝ W''] (l : Filter ι) (V : ι → Set E),
  (∀ k (f g : ι → E → W), UniformContDiffBound l V k f → (∀ᶠ n in l, EqOn (g n) (f n) (V n)) → UniformContDiffBound l V k g) ∧
  (∀ k k' (V' : ι → Set E) (f : ι → E → W), UniformContDiffBound l V k f → k' ≤ k →
    (∀ᶠ n in l, IsOpen (V' n) ∧ V' n ⊆ V n) → UniformContDiffBound l V' k' f) ∧
  (∀ k (f g : ι → E → W), UniformContDiffBound l V k f → UniformContDiffBound l V k g → UniformContDiffBound l V k fun n x => f n x + g n x) ∧
  (∀ k (L : W →L[ℝ] W') (f : ι → E → W), UniformContDiffBound l V k f → UniformContDiffBound l V k fun n x => L (f n x)) ∧
  (∀ k (B : W →L[ℝ] W' →L[ℝ] W'') (f : ι → E → W) (g : ι → E → W'), UniformContDiffBound l V k f → UniformContDiffBound l V k g →
    UniformContDiffBound l V k fun n x => B (f n x) (g n x)) ∧
  (∀ k (f : ι → E → W) (g : ι → E → W'), UniformContDiffBound l V k f → UniformContDiffBound l V k g →
    UniformContDiffBound l V k fun n x => (f n x, g n x)) ∧
  (∀ k (f : ι → E → W), UniformContDiffBound l V (k + 1) f ↔ UniformContDiffBound l V 0 f ∧ UniformContDiffBound l V k fun n => fderiv ℝ (f n)) ∧
  (∀ k (κ : Type) (S : Finset κ) (f : κ → ι → E → W), (∀ᶠ n in l, IsOpen (V n)) →
    (∀ a ∈ S, UniformContDiffBound l V k (f a)) → UniformContDiffBound l V k fun n x => ∑ a ∈ S, f a n x) ∧
  (∀ k (κ : Type) [Fintype κ] (f : ι → E → PiLp 2 fun _ : κ => W), (∀ᶠ n in l, IsOpen (V n)) →
    ((∀ a, UniformContDiffBound l V k fun n x => f n x a) ↔ UniformContDiffBound l V k f))

def UniformContDiffBoundComp : Prop := ∀ (ι E W W' : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
  (l : Filter ι) (V : ι → Set E) (k : ℕ) (f : ι → E → W),
  (∀ (O : ι → Set W) (φ : ι → W → W'), UniformContDiffBound l V k (fun n => fderiv ℝ (f n)) →
    (∀ᶠ n in l, ContDiffOn ℝ ∞ (f n) (V n) ∧ MapsTo (f n) (V n) (O n)) → UniformContDiffBound l O (k + 1) φ →
    UniformContDiffBound l V (k + 1) fun n x => φ n (f n x)) ∧
  (∀ (O K : Set W) (φ : W → W'), IsOpen O → IsCompact K → K ⊆ O → ContDiffOn ℝ ∞ φ O →
    UniformContDiffBound l V k f → (∀ᶠ n in l, MapsTo (f n) (V n) K) → UniformContDiffBound l V k fun n x => φ (f n x)) ∧
  (∀ (O K : Set E) (φ : E → W'), IsOpen O → IsCompact K → K ⊆ O → ContDiffOn ℝ ∞ φ O →
    (∀ᶠ n in l, IsOpen (V n) ∧ V n ⊆ K) → UniformContDiffBound l V k fun _ => φ)

def TendstoSmoothLocallyProperties : Prop := ∀ (ι E W : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (U : Set E) (f : ι → E → W) (g : E → W),
  (∀ l : Filter ι, TendstoSmoothLocally l U f g → LocallyUniformContDiffBounded l U f ∧
    TendstoSmoothLocally l U (fun n => fderiv ℝ (f n)) (fderiv ℝ g) ∧
    (∀ x ∈ U, Tendsto (fun n => f n x) l (𝓝 (g x))) ∧
    (∀ K ⊆ U, IsCompact K → TendstoUniformlyOn f g l K ∧
      (∀ᶠ n in l, ∃ O, IsOpen O ∧ K ⊆ O ∧ ContDiffOn ℝ ∞ (f n) O)) ∧
    (∀ U' ⊆ U, IsOpen U' → TendstoSmoothLocally l U' f g)) ∧
  (∀ l : Filter ι, LocallyUniformContDiffBounded l U f → ∀ K ⊆ U, IsCompact K → ∀ k, ∃ O, IsOpen O ∧ K ⊆ O ∧
    UniformContDiffBound l (fun _ => O) k f) ∧
  (∀ l : Ultrafilter ι, IsOpen U → LocallyUniformContDiffBounded (l : Filter ι) U f →
    (∀ x ∈ U, Tendsto (fun n => f n x) l (𝓝 (g x))) → TendstoSmoothLocally (l : Filter ι) U f g)

def UniformlyBoundedFrames {ι : Type} (l : Filter ι) (U : ι → Set RealFourSpace) (e : ι → Frame) : Prop :=
  ∀ k, ∃ K, ∀ᶠ n in l, (e n).IsSmoothOn (U n) ∧ FrameBoundedOn (e n) (U n) k K

def CovariantCoordinateBounds : Prop := ∀ (ι W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  (l : Filter ι) (U : ι → Set RealFourSpace) (e : ι → Frame), UniformlyBoundedFrames l U e →
  (∀ k, UniformContDiffBound l U k e ∧ UniformContDiffBound l U k (fun n => (e n).coframe) ∧
    ∀ i j m, UniformContDiffBound l U k fun n => (e n).structureCoeff i j m) ∧
  (∀ k (Γ : ι → Connection W) (s : ι → RealFourSpace → W), UniformContDiffBound l U k Γ →
    (∃ C : ℝ, ∀ᶠ n in l, ContDiffOn ℝ ∞ (s n) (U n) ∧ ∀ I : List (Fin 4), I.length ≤ k + 1 →
      ∀ x ∈ U n, ‖iteratedCovariantDerivAlong (e n) (Γ n) I (s n) x‖ ≤ C) → UniformContDiffBound l U (k + 1) s) ∧
  (∀ k (I : List (Fin 4)) (Γ : ι → Connection W) (s : ι → RealFourSpace → W), UniformContDiffBound l U (k + I.length) Γ →
    UniformContDiffBound l U (k + I.length) s → UniformContDiffBound l U k fun n => iteratedCovariantDerivAlong (e n) (Γ n) I (s n))

def RadialDerivEquationBound : Prop := ∀ (ι W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  (l : Filter ι) (U : ι → Set RealFourSpace) (q : ι → RealFourSpace) (u G : ι → RealFourSpace → W) (k : ℕ) (c : ℝ), 1 ≤ c →
  (∀ᶠ n in l, StarConvex ℝ (q n) (U n) ∧ ContDiffOn ℝ ∞ (u n) (U n) ∧
    ∀ x ∈ U n, fderiv ℝ (u n) x (x - q n) + c • u n x = G n x) → UniformContDiffBound l U k G → UniformContDiffBound l U k u

variable {r s : ℕ}

def coordinatePotential (e : Frame) (A : GaugePotential r s) : GaugePotential r s := pullbackPotential A id e.coframe

def matrixEntry (O : RealFourSpace →L[ℝ] RealFourSpace) (m i : Fin 4) : ℝ := O (EuclideanSpace.single i 1) m

def FieldStrengthPullbackNaturality : Prop := ∀ (r s : ℕ) (e e' : Frame) (U U' : Set RealFourSpace) (ψ : RealFourSpace → RealFourSpace)
  (O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)) (A : GaugePotential r s), e.IsSmoothOn U → e'.IsSmoothOn U' → ContDiffOn ℝ ∞ ψ U →
  MapsTo ψ U U' → (∀ x ∈ U, fderiv ℝ ψ x ∘L e x = e' (ψ x) ∘L O x) → ContDiffOn ℝ ∞ A U' →
  ContDiffOn ℝ ∞ (pullbackPotential A ψ O) U ∧
  (∀ x ∈ U, ∀ i j, fieldStrength e (pullbackPotential A ψ O) x i j =
    ∑ m, ∑ n, (matrixEntry (O x) m i * matrixEntry (O x) n j) • fieldStrength e' A (ψ x) m n) ∧
  (∀ x ∈ U, ∀ f, topologicalChargeDensity f (fieldStrength e (pullbackPotential A ψ O) x) = (O x).det * topologicalChargeDensity f (fieldStrength e' A (ψ x))) ∧
  (∀ g : RealFourSpace → GaugeAmbientAlgebra r s, ContDiffOn ℝ ∞ g U' →
    EqOn (pullbackPotential (gaugeTransform e' g A) ψ O) (gaugeTransform e (g ∘ ψ) (pullbackPotential A ψ O)) U)

structure IsSmoothUnitaryOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → GaugeAmbientAlgebra r s)
    (U : Set E) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ g U
  mem_unitary : ∀ x ∈ U, g x ∈ unitary (GaugeAmbientAlgebra r s)

def CurvatureGaugeCovariant : Prop := ∀ (r s : ℕ) (e : Frame) (U : Set RealFourSpace) (A : GaugePotential r s) (g : RealFourSpace → GaugeAmbientAlgebra r s),
  e.IsSmoothOn U → ContDiffOn ℝ ∞ A U → IsSmoothUnitaryOn g U →
  ContDiffOn ℝ ∞ (gaugeTransform e g A) U ∧
  (∀ x ∈ U, ∀ i j, fieldStrength e (gaugeTransform e g A) x i j = InfinitesimalGaugeAlgebra.adjointAction (g x) (fieldStrength e A x i j)) ∧
  (∀ x ∈ U, ∀ i, e.directionalDeriv i g x = g x * InfinitesimalGaugeAlgebra.toGaugeAlgebra (A x i) - InfinitesimalGaugeAlgebra.toGaugeAlgebra (gaugeTransform e g A x i) * g x) ∧
  (∀ h, IsSmoothUnitaryOn h U → EqOn (gaugeTransform e h (gaugeTransform e g A)) (gaugeTransform e (fun x => h x * g x) A) U) ∧
  (EqOn (gaugeTransform e (fun x => star (g x)) (gaugeTransform e g A)) A U) ∧
  (∀ x ∈ U, ∀ ξ, ‖InfinitesimalGaugeAlgebra.adjointAction (g x) ξ‖ = ‖ξ‖) ∧
  (∀ x ∈ U, ∀ f, topologicalChargeDensity f (fieldStrength e (gaugeTransform e g A) x) = topologicalChargeDensity f (fieldStrength e A x)) ∧
  (∀ (I : List (Fin 4)) (u : RealFourSpace → InfinitesimalGaugeAlgebra r s), ContDiffOn ℝ ∞ u U → ∀ x ∈ U,
    iteratedCovariantDerivAlong e (adjointConnection (gaugeTransform e g A)) I (fun y => InfinitesimalGaugeAlgebra.adjointAction (g y) (u y)) x =
      InfinitesimalGaugeAlgebra.adjointAction (g x) (iteratedCovariantDerivAlong e (adjointConnection A) I u x))

def ParallelTransportExists : Prop := ∀ (r s : ℕ) (U : Set RealFourSpace) (b : ℝ × RealFourSpace → InfinitesimalGaugeAlgebra r s), IsOpen U →
  ContDiffOn ℝ ∞ b (univ ×ˢ U) → ∃ g : ℝ × RealFourSpace → GaugeAmbientAlgebra r s, IsSmoothUnitaryOn g (Ioo (-1 : ℝ) 2 ×ˢ U) ∧
    (∀ x ∈ U, g (0, x) = 1) ∧ ∀ t ∈ Ioo (-1 : ℝ) 2, ∀ x ∈ U,
      HasDerivAt (fun t => g (t, x)) (g (t, x) * InfinitesimalGaugeAlgebra.toGaugeAlgebra (b (t, x))) t

def ContractionGaugeExists : Prop := ∀ (r s : ℕ) (U Ω : Set RealFourSpace) (q : RealFourSpace) (H : ℝ × RealFourSpace → RealFourSpace) (A : GaugePotential r s),
  IsOpen U → IsOpen Ω → ContDiffOn ℝ ∞ A Ω → ContDiffOn ℝ ∞ H (univ ×ˢ U) →
  MapsTo H (univ ×ˢ U) Ω → (∀ x ∈ U, H (0, x) = q ∧ H (1, x) = x) →
  ∃ g : ℝ × RealFourSpace → GaugeAmbientAlgebra r s, IsSmoothUnitaryOn g (Ioo (-1 : ℝ) 2 ×ˢ U) ∧ ∀ x ∈ U, ∀ i,
    gaugeTransform Frame.flat (fun y => g (1, y)) A x i = ∫ t in (0 : ℝ)..1, InfinitesimalGaugeAlgebra.adjointAction (g (t, x))
      (∑ m, ∑ n, (fderiv ℝ H (t, x) (1, 0) m * fderiv ℝ H (t, x) (0, EuclideanSpace.single i 1) n) •
        fieldStrength Frame.flat A (H (t, x)) m n)

def IsRadialGauge (e : Frame) (A : GaugePotential r s) (q : RealFourSpace) (U : Set RealFourSpace) : Prop :=
  ∀ x ∈ U, ∑ m, (x - q) m • coordinatePotential e A x m = 0

def RadialGaugeExists : Prop := ∀ (r s : ℕ) (e : Frame) (U : Set RealFourSpace) (q : RealFourSpace) (A : GaugePotential r s),
  e.IsSmoothOn U → StarConvex ℝ q U → ContDiffOn ℝ ∞ A U →
  ∃ g, IsSmoothUnitaryOn g U ∧ IsRadialGauge e (gaugeTransform e g A) q U

def RadialGaugeBound : Prop := ∀ (r s : ℕ) (ι : Type) (l : Filter ι) (U : ι → Set RealFourSpace) (q : ι → RealFourSpace)
  (e : ι → Frame) (A : ι → GaugePotential r s) (R : ℝ), UniformlyBoundedFrames l U e →
  (∀ᶠ n in l, StarConvex ℝ (q n) (U n) ∧ U n ⊆ ball (q n) R ∧ ContDiffOn ℝ ∞ (A n) (U n) ∧
    IsRadialGauge (e n) (A n) (q n) (U n)) →
  (∀ k, ∃ C : ℝ, ∀ᶠ n in l, ∀ I : List (Fin 4), I.length ≤ k → ∀ i j, ∀ x ∈ U n,
    ‖iteratedCovariantDerivAlong (e n) (adjointConnection (A n)) I (fun y => fieldStrength (e n) (A n) y i j) x‖ ≤ C) →
  ∀ k, UniformContDiffBound l U k A

def GaugeTransformBoundIff : Prop := ∀ (r s : ℕ) (ι : Type) (l : Filter ι) (U : ι → Set RealFourSpace)
  (e : ι → Frame) (A : ι → GaugePotential r s) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (k : ℕ), UniformlyBoundedFrames l U e →
  (∀ᶠ n in l, IsSmoothUnitaryOn (g n) (U n)) → UniformContDiffBound l U k A →
  (UniformContDiffBound l U k (fun n => gaugeTransform (e n) (g n) (A n)) ↔ UniformContDiffBound l U (k + 1) g)

end MonopoleEquations
