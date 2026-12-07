import MonopoleEquations.RadialAndCylinderGauges.MetricAndCovarianceProperties
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PlanarFieldEquations
def IsOrthogonalComplexStructure {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (J : E →L[ℝ] E) : Prop :=
  (∀ v, J (J v) = -v) ∧ ∀ v w, ⟪J v, w⟫ = -⟪v, J w⟫
def dbar {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (J : E →L[ℝ] E) (f : ℂ → E) (z : ℂ) : E :=
  derivAlongReal f z - J (derivAlongImag f z)
def IteratedFDerivBoundedOn {X A : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup A] [NormedSpace ℝ A]
    (j : ℕ) (C : ℝ) (f : X → A) (S : Set X) : Prop := ∀ i ≤ j, ∀ x ∈ S, ‖iteratedFDeriv ℝ i f x‖ ≤ C
def radialIntegral {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (z₀ : ℂ) (F : ℂ → A) (z : ℂ) : A :=
  ∫ s in (0 : ℝ)..1, s • F (z₀ + s • (z - z₀))
def curvatureComponent (a b : ℂ → GaugeAlgebra) (z : ℂ) : GaugeAlgebra := derivAlongReal b z - derivAlongImag a z + InfinitesimalGaugeAlgebra.bracket (a z) (b z)
def gaugeTransformComponent (g : ℂ → GaugeAmbientAlgebra 2 2) (a : ℂ → GaugeAlgebra) (v : ℂ) (z : ℂ) : GaugeAlgebra :=
  InfinitesimalGaugeAlgebra.adjointAction (g z) (a z) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (fderiv ℝ g z v * star (g z))
def ExpBoundedOnLeftHalfPlane {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (a s₀ : ℝ) (C : ℕ → ℝ) (f : ℂ → A) : Prop :=
  ∀ j (w : ℂ), w.re ≤ s₀ → iteratedFDerivNorm j f w ≤ C j * Real.exp (a * w.re)
def matterTorusWeights : Fin 16 → Fin 4 → ℤ := ![![1, 0, 1, 0], ![1, 0, -1, 0], ![-1, 0, 1, 0], ![-1, 0, -1, 0],
  ![1, 2, 1, 0], ![1, 2, -1, 0], ![-1, 2, 1, 0], ![-1, 2, -1, 0], ![1, -2, 1, 0], ![1, -2, -1, 0],
  ![-1, -2, 1, 0], ![-1, -2, -1, 0], ![1, 0, 0, 1], ![1, 0, 0, -1], ![-1, 0, 0, 1], ![-1, 0, 0, -1]]
def InSlice (δ : ℝ) (v : MatterSpace) : Prop := ‖v - basePointSpinor‖ ≤ δ ∧ ∀ ξ, ⟪v - basePointSpinor, infinitesimalRepresentation ξ basePointSpinor⟫ = 0
end PlanarFieldEquations
open PlanarFieldEquations

def DbarIntegralIdentities : Prop := (∀ X Y : ℂ → ℝ, ContDiff ℝ 1 X → ContDiff ℝ 1 Y → HasCompactSupport X → HasCompactSupport Y →
    ∫ z, (derivAlongReal X z + derivAlongImag Y z) = 0) ∧
  (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ J : E →L[ℝ] E, IsOrthogonalComplexStructure J → ∀ f : ℂ → E, ContDiff ℝ 2 f → HasCompactSupport f →
    ∫ z, (‖derivAlongReal f z‖ ^ 2 + ‖derivAlongImag f z‖ ^ 2) = ∫ z, ‖dbar J f z‖ ^ 2) ∧
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ f : ℂ → E, ContDiff ℝ 1 f → HasCompactSupport f →
    ∫ z, ‖f z‖ ^ 4 ≤ 4 * (∫ z, ‖f z‖ ^ 2) * ∫ z, (‖derivAlongReal f z‖ ^ 2 + ‖derivAlongImag f z‖ ^ 2)
def DbarSupBound : Prop := ∀ ρ > 0, ∃ C, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E], ∀ J : E →L[ℝ] E, IsOrthogonalComplexStructure J →
  ∀ f : ℂ → E, ContDiff ℝ 1 f → tsupport f ⊆ ball 0 ρ → ∀ z,
  ‖f z‖ ^ 4 ≤ C * ∫ x, ‖dbar J f x‖ ^ 4
def DbarInteriorEstimates : Prop := ∀ ρ ρ' : ℝ, 0 < ρ → ρ < ρ' → ∃ C, ∀ (E : Type) [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E], ∀ J : E →L[ℝ] E, IsOrthogonalComplexStructure J →
  ∀ (z₀ : ℂ) (f : ℂ → E), ContDiffOn ℝ ∞ f (ball z₀ ρ') →
  ∀ M, 0 ≤ M →
  ((∀ p ∈ ({fun z => ‖f z‖ ^ 2, fun z => ‖dbar J f z‖ ^ 2} : Set (ℂ → ℝ)), IntegrableOn p (ball z₀ ρ') ∧ ∫ z in ball z₀ ρ', p z ≤ M) →
    ∫ z in ball z₀ ρ, iteratedFDerivNorm 1 f z ^ 2 ≤ C * M ∧ ∫ z in ball z₀ ρ, ‖f z‖ ^ 4 ≤ C * M ^ 2) ∧
  ((∀ p ∈ ({fun z => ‖f z‖ ^ 4, fun z => ‖dbar J f z‖ ^ 4} : Set (ℂ → ℝ)), IntegrableOn p (ball z₀ ρ') ∧ ∫ z in ball z₀ ρ', p z ≤ M) →
    ∀ z ∈ ball z₀ ρ, ‖f z‖ ^ 4 ≤ C * M)
def CompositionDerivBounds : Prop := ∀ (j : ℕ) (K : ℝ), ∃ C, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E], ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
  (G : ℂ × E → A) (f : ℂ → E) (U : Set ℂ) (z : ℂ), IsOpen U → z ∈ U → ContDiffOn ℝ ∞ f U →
  ContDiffOn ℝ ∞ G (U ×ˢ Set.univ) → IteratedFDerivBoundedOn (j + 1) K G {(z, f z)} → IteratedFDerivBoundedOn j K f {z} →
  IteratedFDerivBoundedOn j C (fun x => G (x, f x)) {z} ∧ iteratedFDerivNorm (j + 1) (fun x => G (x, f x)) z ≤ C * (1 + iteratedFDerivNorm (j + 1) f z)
def RadialIntegralBounds : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (z₀ : ℂ) (ρ : ℝ) (F : ℂ → E), ContDiffOn ℝ ∞ F (ball z₀ ρ) →
  ContDiffOn ℝ ∞ (radialIntegral z₀ F) (ball z₀ ρ) ∧ ∀ (j : ℕ) (ρ' M : ℝ), ρ' < ρ →
  ((∀ z ∈ ball z₀ ρ', iteratedFDerivNorm j F z ≤ M) → ∀ z ∈ ball z₀ ρ', iteratedFDerivNorm j (radialIntegral z₀ F) z ≤ M) ∧
  (∫ z in ball z₀ ρ', iteratedFDerivNorm j (radialIntegral z₀ F) z ^ 2 ≤ ∫ z in ball z₀ ρ', iteratedFDerivNorm j F z ^ 2) ∧
  ∫ z in ball z₀ ρ', iteratedFDerivNorm j (radialIntegral z₀ F) z ^ 4 ≤ ∫ z in ball z₀ ρ', iteratedFDerivNorm j F z ^ 4
def RadialGaugeBootstrap : Prop := ∀ (j : ℕ) (ρ ρ' K M β : ℝ), 0 < ρ → ρ < ρ' → ∃ C, ∀ (E : Type) [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E], ∀ J : E →L[ℝ] E, IsOrthogonalComplexStructure J → ∀ (A : Type) [NormedAddCommGroup A]
  [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] (B₁ B₂ : A →L[ℝ] E →L[ℝ] E) (G : ℂ × E → A) (H : ℂ × E → E)
  (z₀ : ℂ) (f : ℂ → E) (a b : ℂ → A), ‖B₁‖ ≤ β → ‖B₂‖ ≤ β → ContDiffOn ℝ ∞ f (ball z₀ ρ') →
  ContDiffOn ℝ ∞ G (ball z₀ ρ' ×ˢ Set.univ) → ContDiffOn ℝ ∞ H (ball z₀ ρ' ×ˢ Set.univ) →
  IteratedFDerivBoundedOn j K G (ball z₀ ρ' ×ˢ closedBall 0 M) → IteratedFDerivBoundedOn j K H (ball z₀ ρ' ×ˢ closedBall 0 M) →
  (∀ z ∈ ball z₀ ρ', ‖f z‖ ≤ M ∧ a z = -(z - z₀).im • radialIntegral z₀ (fun x => G (x, f x)) z ∧
    b z = (z - z₀).re • radialIntegral z₀ (fun x => G (x, f x)) z ∧ dbar J f z = B₁ (a z) (f z) + B₂ (b z) (f z) + H (z, f z)) →
  IteratedFDerivBoundedOn j C f (ball z₀ ρ) ∧ IteratedFDerivBoundedOn j C a (ball z₀ ρ) ∧ IteratedFDerivBoundedOn j C b (ball z₀ ρ)
def LinearDbarInteriorEstimates : Prop := ∀ (j : ℕ) (ρ ρ' K : ℝ), 0 < ρ → ρ < ρ' → ∃ C, ∀ (E : Type) [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E], ∀ J : E →L[ℝ] E, IsOrthogonalComplexStructure J →
  ∀ (z₀ : ℂ) (f s : ℂ → E) (Z : ℂ → E →L[ℝ] E)
  (M : ℝ), ContDiffOn ℝ ∞ f (ball z₀ ρ') → ContDiffOn ℝ ∞ s (ball z₀ ρ') → ContDiffOn ℝ ∞ Z (ball z₀ ρ') →
  IteratedFDerivBoundedOn (j + 1) K Z (ball z₀ ρ') → (∀ z ∈ ball z₀ ρ', dbar J f z = Z z (f z) + s z) →
  (IntegrableOn (‖f ·‖ ^ 2) (ball z₀ ρ') ∧ ∫ z in ball z₀ ρ', ‖f z‖ ^ 2 ≤ M ^ 2) → 0 ≤ M →
  (∀ i ≤ j + 1, IntegrableOn (iteratedFDerivNorm i s · ^ 2) (ball z₀ ρ') ∧ ∫ z in ball z₀ ρ', iteratedFDerivNorm i s z ^ 2 ≤ M ^ 2) →
  IteratedFDerivBoundedOn j (C * M) f (ball z₀ ρ) ∧ ∀ i ≤ j + 2, ∫ z in ball z₀ ρ, iteratedFDerivNorm i f z ^ 2 ≤ C * M ^ 2
def DiscSupInterpolationBounds : Prop := (∃ C, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    ∀ (z₀ : ℂ) (f : ℂ → E) (j : ℕ), ContDiffOn ℝ ∞ f (ball z₀ (1 / 4)) →
    (∀ i ≤ j + 2, IntegrableOn (iteratedFDerivNorm i f · ^ 2) (ball z₀ (1 / 4))) →
    iteratedFDerivNorm j f z₀ ^ 2 ≤ C * ∑ i ∈ Finset.range 3, ∫ z in ball z₀ (1 / 4), iteratedFDerivNorm (j + i) f z ^ 2) ∧
  (∀ j : ℕ, ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ (m : ℕ) (C : ℝ), ∀ (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E], ∀ (z₀ : ℂ) (f : ℂ → E) (K M : ℝ), 1 ≤ K → 0 ≤ M →
    ContDiffOn ℝ ∞ f (ball z₀ 1) → IteratedFDerivBoundedOn m K f (ball z₀ 1) → ∫ z in ball z₀ 1, ‖f z‖ ^ 2 ≤ M →
    ∀ i ≤ j, iteratedFDerivNorm i f z₀ ^ 2 ≤ C * K ^ 2 * M ^ θ ∨ 1 ≤ M)
def ExistsRadialGauge : Prop := ∀ (z₀ : ℂ) (ρ : ℝ) (a b : ℂ → GaugeAlgebra), 0 < ρ → ContDiffOn ℝ ∞ a (ball z₀ ρ) →
  ContDiffOn ℝ ∞ b (ball z₀ ρ) → ∃ g, IsSmoothUnitaryGauge (ball z₀ ρ) g ∧ g z₀ = 1 ∧ ∀ z ∈ ball z₀ ρ,
    gaugeTransformComponent g a 1 z = -(z - z₀).im • radialIntegral z₀ (curvatureComponent (gaugeTransformComponent g a 1) (gaugeTransformComponent g b Complex.I)) z ∧
    gaugeTransformComponent g b Complex.I z = (z - z₀).re • radialIntegral z₀ (curvatureComponent (gaugeTransformComponent g a 1) (gaugeTransformComponent g b Complex.I)) z
def ExistsTemporalGauge : Prop := ∀ (s₀ s₁ ε : ℝ) (a : ℂ → GaugeAlgebra) (C : ℕ → ℝ), s₀ < s₁ → 0 < ε →
  ContDiffOn ℝ ∞ a {w | w.re < s₁} → ExpBoundedOnLeftHalfPlane ε s₀ C a → ∃ g, IsSmoothUnitaryGauge {w | w.re < s₁} g ∧
  (∀ w : ℂ, w.re < s₁ → gaugeTransformComponent g a 1 w = 0) ∧ (∃ C', ExpBoundedOnLeftHalfPlane ε s₀ C' fun w => g w - 1) ∧
  ∀ n ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ p : ℝ, (∀ w : ℂ, w.re < s₁ → a w = InfinitesimalGaugeAlgebra.adjointAction n (a (w + p * Complex.I))) →
    ∀ w : ℂ, w.re < s₁ → g w * n = n * g (w + p * Complex.I)
def TransitionFunctionBounds : Prop := ∀ (j : ℕ) (K : ℝ), ∃ C, ∀ (U : Set ℂ) (g : ℂ → GaugeAmbientAlgebra 2 2) (a b : ℂ → GaugeAlgebra) (z : ℂ), IsOpen U →
  z ∈ U → IsSmoothUnitaryGauge U g → ContDiffOn ℝ ∞ a U → ContDiffOn ℝ ∞ b U → IteratedFDerivBoundedOn j K a {z} → IteratedFDerivBoundedOn j K b {z} →
  IteratedFDerivBoundedOn j K (gaugeTransformComponent g a 1) {z} → IteratedFDerivBoundedOn j K (gaugeTransformComponent g b Complex.I) {z} → IteratedFDerivBoundedOn (j + 1) C g {z}
def SecondOrderComparison : Prop := ∀ (N v p f : ℝ → ℝ) (X p₀ γ C : ℝ), ContDiffOn ℝ 2 N (Set.Iic X) → ContDiffOn ℝ 2 v (Set.Iic X) →
  0 ≤ γ → γ < p₀ → (∀ s < X, p₀ ^ 2 ≤ p s ∧ p s * N s - f s ≤ deriv (deriv N) s ∧
    deriv (deriv v) s ≤ p s * v s - f s ∧ 0 ≤ v s ∧ N s ≤ C * Real.exp (-γ * s)) → N X ≤ v X → ∀ s ≤ X, N s ≤ v s
def TwistedDerivL2LowerBound : Prop := ∀ (f : ℝ → ℂ) (a κ : ℝ), ContDiff ℝ 1 f → 0 ≤ κ → (∀ n : ℤ, κ ≤ |a + 2 * n|) →
  (∀ θ, f (θ + Real.pi) = Complex.exp (Real.pi * a * Complex.I) * f θ) →
  κ ^ 2 * ∫ θ in (0 : ℝ)..Real.pi, ‖f θ‖ ^ 2 ≤ ∫ θ in (0 : ℝ)..Real.pi, ‖deriv f θ‖ ^ 2
def MatterWeightDecomposition : Prop := ∃ Ψ : MatterSpace ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 16), ∀ y θ v i,
  Ψ (bifundamentalDoubletFirstRep.groupAction (torusExp y θ) v) i = Complex.exp ((θ * ∑ k, (matterTorusWeights i k : ℝ) * y k : ℝ) * Complex.I) * Ψ v i
def ExistsPointwiseUnitaryGauge : Prop := ∃ δ₀ > 0, ∃ C ≥ (1 : ℝ),
  (∀ δ ≤ δ₀, ∀ v, NearBasePointOrbit δ v → ∃ g ∈ unitary (GaugeAmbientAlgebra 2 2), InSlice (C * δ) (bifundamentalDoubletFirstRep.groupAction g v)) ∧
  (∀ v, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), InSlice (C * δ₀) v → InSlice (C * δ₀) (bifundamentalDoubletFirstRep.groupAction g v) → bifundamentalDoubletFirstRep.groupAction g = 1) ∧
  ∃ k : MatterSpace → GaugeAmbientAlgebra 2 2, ContDiffOn ℝ ∞ k (ball basePointSpinor (2 * δ₀)) ∧ k basePointSpinor = 1 ∧ ∀ v ∈ ball basePointSpinor (2 * δ₀),
    k v ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ InSlice (C * ‖v - basePointSpinor‖) (bifundamentalDoubletFirstRep.groupAction (k v) v)
def DefectZeroSetEstimates : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' →
  (∃ c > 0, ∀ v, doubletFirstDefect t₀ t' v + (‖v‖ ^ 2 - 3) ^ 2 / 3 ≤ c → ∀ ξ, c * ‖ξ‖ ≤ ‖infinitesimalRepresentation ξ v‖) ∧
  (∀ δ > 0, ∃ b > 0, ∀ v, doubletFirstDefect t₀ t' v ≤ b → |‖v‖ ^ 2 - 3| ≤ b →
    (∀ k : Fin 3, ‖(if k = 0 then imaginaryUnitAction 0 v else 0) + infinitesimalRepresentation (scaledPolarizedMomentMap (doubletCouplings t₀ t') v v k) v‖ ≤ b) → NearBasePointOrbit δ v) ∧
  ∃ c > 0, ∃ δ > 0, ∀ v, InSlice δ v → ∀ ξ : GaugeAlgebra, ∀ w, (∀ η, ⟪w, infinitesimalRepresentation η basePointSpinor⟫ = 0) →
    c * (‖ξ‖ + ‖w‖) ≤ ‖w + infinitesimalRepresentation ξ v‖
def UnitaryGaugeOnConvex : Prop := ∃ δ₀ > 0, ∃ C ≥ (1 : ℝ), ∀ (U : Set ℂ) (Φ : ℂ → MatterSpace) (δ : ℝ), IsOpen U → Convex ℝ U →
  ContDiffOn ℝ ∞ Φ U → δ ≤ δ₀ → (∀ z ∈ U, NearBasePointOrbit δ (Φ z)) →
  ∃ k, IsSmoothUnitaryGauge U k ∧ ∀ z ∈ U, InSlice (C * δ) (bifundamentalDoubletFirstRep.groupAction (k z) (Φ z))
def CoshWeightedL2Inequality : Prop := ∀ (f : ℂ → ℝ) (R : ℝ), 0 ≤ R → ContDiff ℝ 1 f → HasCompactSupport f →
  ∫ z in {z : ℂ | R ≤ ‖z‖}, f z ^ 2 * coshWeight z ≤ 2 * ∫ z in {z : ℂ | R ≤ ‖z‖}, (derivAlongReal f z ^ 2 + derivAlongImag f z ^ 2) * coshWeight z
def DbarUniqueContinuation : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ J : E →L[ℝ] E, IsOrthogonalComplexStructure J → ∀ (U O : Set ℂ) (f : ℂ → E), IsOpen U → IsPreconnected U → ContDiffOn ℝ ∞ f U →
  (∀ z ∈ U, ∃ C, ∀ᶠ x in 𝓝 z, ‖dbar J f x‖ ≤ C * ‖f x‖) → IsOpen O → O.Nonempty → O ⊆ U →
  (∀ z ∈ O, f z = 0) → ∀ z ∈ U, f z = 0
end MonopoleEquations
