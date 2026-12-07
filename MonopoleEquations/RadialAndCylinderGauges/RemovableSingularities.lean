import MonopoleEquations.RadialAndCylinderGauges.CylinderChartDecay
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PlanarFieldEquations
def actionKernel : Set (GaugeAmbientAlgebra 2 2) := {g | g ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ bifundamentalDoubletFirstRep.groupAction g = 1}
def centralInvolution : GaugeAmbientAlgebra 2 2 := centralElement ![-1, 1] ![1, 1]
def InAlcove (y : Fin 4 → ℝ) : Prop := |y 0| ≤ 1 / 2 ∧ |y 1| ≤ 1 / 2
def allTypes : Set (Fin 4 → ℝ) := {y |
  (((y 0 = 1 / 6 ∨ y 0 = -1 / 2) ∧ ∃ k l : ℤ, y 2 = 2 * k / 3 ∧ y 3 = 2 * l / 3) ∨
   ((y 0 = -1 / 6 ∨ y 0 = 1 / 2) ∧ ∃ k l : ℤ, y 2 = 1 / 3 + 2 * k / 3 ∧ y 3 = 1 / 3 + 2 * l / 3)) ∧
  (y 1 = 1 / 6 ∨ y 1 = -1 / 2 ∨ y 1 = -1 / 6 ∨ y 1 = 1 / 2)}
open Classical in
def typeClassSign (y : Fin 4 → ℝ) : ℝ := if y 1 = 1 / 6 ∨ y 1 = -1 / 2 then 1 else -1
def evenLatticeShift (y : Fin 4 → ℝ) (a b : ℤ) : Fin 4 → ℝ := ![y 0, y 1, y 2 + 2 * a, y 3 + 2 * b]
def puncturedDisc (ρ : ℝ) : Set ℂ := ball 0 ρ \ {0}
section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
def ScaledDerivBigONearOrigin (a ρ : ℝ) (f : ℂ → A) : Prop := ContDiffOn ℝ ∞ f (puncturedDisc (2 * ρ)) ∧
  ∀ j, ∃ C, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ρ → ‖z‖ ^ j * iteratedFDerivNorm j f z ≤ C * ‖z‖ ^ a
noncomputable def DerivsConstPlusBigOUpTo (β ρ : ℝ) : ℕ → (ℂ → A) → Prop
  | 0, f => ∃ c, ScaledDerivBigONearOrigin β ρ fun z => f z - c
  | j + 1, f => (∃ c, ScaledDerivBigONearOrigin β ρ fun z => f z - c) ∧ DerivsConstPlusBigOUpTo β ρ j (derivAlongReal f) ∧ DerivsConstPlusBigOUpTo β ρ j (derivAlongImag f)
def radialMomentIntegral (k : ℕ) (F : ℂ → A) (z : ℂ) : A := ∫ s in (0 : ℝ)..1, s ^ k • F (s • z)
def ExtendsSmoothlyOverOrigin (ρ : ℝ) (f : ℂ → A) : Prop := ∃ F, ContDiffOn ℝ ∞ F (ball 0 ρ) ∧ ∀ z ∈ puncturedDisc ρ, F z = f z
def AllDerivsWeightedL2AwayFromOrigin (f : ℂ → A) : Prop := ∀ j, ∃ C, WeightedL2BoundAwayFromOrigin 0 j C f
def AllDerivsBoundedAwayFromOrigin (f : ℂ → A) : Prop := ∀ j, ∃ C, ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → iteratedFDerivNorm j f z ≤ C
end
end PlanarFieldEquations
open PlanarFieldEquations

def ActionKernelProperties : Prop := (1 : GaugeAmbientAlgebra 2 2) ∈ actionKernel ∧ actionKernel.Finite ∧
  (∀ γ ∈ actionKernel, (∀ g, γ * g = g * γ) ∧ γ * γ = 1 ∧ star γ = γ ∧ (∀ γ' ∈ actionKernel, γ * γ' ∈ actionKernel ∧ (‖γ - γ'‖ < 2 → γ = γ')) ∧
    (∀ v, fieldSymmetryAction (1, 1, γ) v = v) ∧ (∀ y, equationSymmetryAction (1, 1, γ) y = y) ∧ (∀ ξ, InfinitesimalGaugeAlgebra.adjointAction γ ξ = ξ) ∧
    (γ.1 1 = 1 ∨ γ.1 1 = -1) ∧
    ∀ (m : WarpedMetric) (g : ℂ → GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace) (z : ℂ), planarGaugeAction m (fun x => γ * g x) c z = planarGaugeAction m g c z) ∧
  centralInvolution ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ (∀ g, centralInvolution * g = g * centralInvolution) ∧ centralInvolution * centralInvolution = 1 ∧ centralInvolution.1 1 = 1 ∧
  (∀ v, bifundamentalDoubletFirstRep.groupAction centralInvolution v = -v) ∧ (∀ v, fieldSymmetryAction (-1, -1, 1) v = fieldSymmetryAction (1, 1, centralInvolution) v) ∧
  (∀ y, equationSymmetryAction (-1, -1, 1) y = equationSymmetryAction (1, 1, centralInvolution) y) ∧ rotationLift (2 * Real.pi) 1 = (-1, -1, 1) ∧
  imaginaryUnitGauge * imaginaryUnitGauge * centralInvolution ∈ actionKernel ∧ (∀ g, imaginaryUnitGauge * imaginaryUnitGauge * g = g * (imaginaryUnitGauge * imaginaryUnitGauge)) ∧ imaginaryUnitGauge = torusExp ![1 / 2, 1 / 2, 0, 0] Real.pi ∧
  (∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), bifundamentalDoubletFirstRep.groupAction g basePointSpinor = basePointSpinor → g ∈ actionKernel) ∧
  (∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ‖g‖ ≤ 1) ∧ IsCompact (unitary (GaugeAmbientAlgebra 2 2) : Set (GaugeAmbientAlgebra 2 2)) ∧
  ∀ (X : Type) [TopologicalSpace X] (S : Set X) (s : X → GaugeAmbientAlgebra 2 2), IsPreconnected S → ContinuousOn s S →
    ((∀ x ∈ S, s x ∈ actionKernel) → ∀ x ∈ S, ∀ x' ∈ S, s x = s x') ∧
    ∀ η < (1 : ℝ), (∀ x ∈ S, ∃ γ ∈ actionKernel, ‖s x - γ‖ ≤ η) → S.Nonempty → ∃ γ ∈ actionKernel, ∀ x ∈ S, ‖s x - γ‖ ≤ η

def TypeClassificationProperties : Prop := (∀ h ∈ unitary (GaugeAmbientAlgebra 2 2), ∃ p ∈ unitary (GaugeAmbientAlgebra 2 2), ∃ y, InAlcove y ∧ p * h * star p = typeIsotropy y) ∧
  (∀ y, typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ (InAlcove y → (typeIsotropy y ^ 3 * centralInvolution ∈ actionKernel ↔ y ∈ allTypes)) ∧
    ∀ a b, typeIsotropy (evenLatticeShift y a b) = typeIsotropy y ∧ (y ∈ allTypes → evenLatticeShift y a b ∈ allTypes) ∧
      ∀ θ, torusExp (evenLatticeShift y a b) θ = torusExp ![0, 0, 2 * a, 2 * b] θ * torusExp y θ) ∧
  (∀ y ∈ allTypes, InAlcove y ∧ AdmissibleExponentsAt 0 y ∧ IsSign (typeClassSign y) ∧ (typeIsotropy y ^ 3).1 1 = ((-typeClassSign y : ℝ) : ℍ) ∧ (y ∈ positiveClassTypes ↔ typeClassSign y = 1)) ∧
  positiveClassTypes ⊆ allTypes ∧ (∀ y y' θ, torusExp y θ * torusExp y' θ = torusExp (y + y') θ ∧ star (torusExp y θ) = torusExp y (-θ) ∧
    ∀ a : ℝ, torusExp (a • y) θ = torusExp y (a * θ)) ∧ (∀ y, ContDiff ℝ ∞ (torusExp y) ∧ torusExp y 0 = 1) ∧
  ∀ a b : ℝ, |a| ≤ 1 / 2 → |b| ≤ 1 / 2 → Real.sin (Real.pi * a) = Real.sin (Real.pi * b) → a = b

def ScaledDerivBigOCalculus : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A],
  ∀ (A' : Type) [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A'],
  ∀ (A'' : Type) [NormedAddCommGroup A''] [NormedSpace ℝ A''] [FiniteDimensional ℝ A''],
  ∀ ρ > (0 : ℝ),
  (∀ (a a' : ℝ) (f : ℂ → A), ScaledDerivBigONearOrigin a ρ f → (a' ≤ a → ScaledDerivBigONearOrigin a' ρ f) ∧ (∀ ρ' > 0, ρ' ≤ ρ → ScaledDerivBigONearOrigin a ρ' f) ∧
    ScaledDerivBigONearOrigin (a - 1) ρ (derivAlongReal f) ∧ ScaledDerivBigONearOrigin (a - 1) ρ (derivAlongImag f) ∧ (∀ g, Set.EqOn f g (puncturedDisc (2 * ρ)) → ScaledDerivBigONearOrigin a ρ g) ∧
    (∀ g, ScaledDerivBigONearOrigin a ρ g → ScaledDerivBigONearOrigin a ρ fun z => f z + g z) ∧ (∀ L : A →L[ℝ] A', ScaledDerivBigONearOrigin a ρ fun z => L (f z)) ∧
    (∀ (L : A →L[ℝ] A' →L[ℝ] A'') (g : ℂ → A'), ScaledDerivBigONearOrigin a' ρ g → ScaledDerivBigONearOrigin (a + a') ρ fun z => L (f z) (g z)) ∧
    (∀ g : ℂ → A', ScaledDerivBigONearOrigin a ρ g → ScaledDerivBigONearOrigin a ρ fun z => (f z, g z)) ∧
    (∃ C, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ρ → ‖f z‖ ≤ C * ‖z‖ ^ a) ∧
    (ContDiffOn ℝ ∞ f puncturedPlane → ∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C f)) ∧
  (∀ (a : ℝ) (f : ℂ → A), ContDiffOn ℝ ∞ f puncturedPlane → (∀ j, ∃ C, ScaledDerivBoundNearOrigin a j C f) → ρ ≤ 1 → ScaledDerivBigONearOrigin a ρ f) ∧
  (∀ (a : ℝ) (f : ℂ → A), ContDiffOn ℝ ∞ f (puncturedDisc (2 * ρ)) → (∃ C, ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ρ → ‖f z‖ ≤ C * ‖z‖ ^ a) →
    ScaledDerivBigONearOrigin (a - 1) ρ (derivAlongReal f) → ScaledDerivBigONearOrigin (a - 1) ρ (derivAlongImag f) → ScaledDerivBigONearOrigin a ρ f) ∧
  (∀ f : ℂ → A, ContDiffOn ℝ ∞ f (ball 0 (2 * ρ)) → ScaledDerivBigONearOrigin 0 ρ f ∧ ScaledDerivBigONearOrigin 1 ρ fun z => f z - f 0) ∧
  (∀ b : ℝ, ScaledDerivBigONearOrigin b ρ fun z : ℂ => ‖z‖ ^ b) ∧ ScaledDerivBigONearOrigin 1 ρ (fun z : ℂ => z.re) ∧ ScaledDerivBigONearOrigin 1 ρ (fun z : ℂ => z.im) ∧
  ∀ (G : A → A') (O : Set A) (c : A) (a : ℝ) (f : ℂ → A), IsOpen O → ContDiffOn ℝ ∞ G O → c ∈ O → 0 < a →
    ScaledDerivBigONearOrigin a ρ (fun z => f z - c) → ∃ ρ' > 0, ρ' ≤ ρ ∧ (∀ z ∈ puncturedDisc (2 * ρ'), f z ∈ O) ∧ ScaledDerivBigONearOrigin a ρ' fun z => G (f z) - G c

def ScaledDerivBigOIffExpBound : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A],
  ∀ (a ρ : ℝ) (f : ℂ → A), 0 < ρ → ContDiffOn ℝ ∞ f (puncturedDisc (2 * ρ)) →
  (ScaledDerivBigONearOrigin a ρ f ↔ ∃ C, ExpBoundedOnLeftHalfPlane a (Real.log ρ) C fun w => f (Complex.exp w))

def LeftHalfPlaneExpBoundCalculus : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A],
  ∀ (A' : Type) [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A'],
  ∀ (A'' : Type) [NormedAddCommGroup A''] [NormedSpace ℝ A''] [FiniteDimensional ℝ A''],
  ∀ (s₀ s₁ : ℝ), s₀ < s₁ →
  (∀ (a a' : ℝ) (f : ℂ → A) (C : ℕ → ℝ), ContDiffOn ℝ ∞ f {w | w.re < s₁} → ExpBoundedOnLeftHalfPlane a s₀ C f →
    (a' ≤ a → ∃ C', ExpBoundedOnLeftHalfPlane a' s₀ C' f) ∧ (∃ C', ExpBoundedOnLeftHalfPlane a s₀ C' (derivAlongReal f) ∧ ExpBoundedOnLeftHalfPlane a s₀ C' (derivAlongImag f)) ∧
    (∀ L : A →L[ℝ] A', ∃ C', ExpBoundedOnLeftHalfPlane a s₀ C' fun w => L (f w)) ∧
    (∀ g D, ContDiffOn ℝ ∞ g {w | w.re < s₁} → ExpBoundedOnLeftHalfPlane a s₀ D g → ∃ C', ExpBoundedOnLeftHalfPlane a s₀ C' fun w => f w + g w) ∧
    (∀ (L : A →L[ℝ] A' →L[ℝ] A'') (g : ℂ → A') D, ContDiffOn ℝ ∞ g {w | w.re < s₁} → ExpBoundedOnLeftHalfPlane a' s₀ D g →
      ∃ C', ExpBoundedOnLeftHalfPlane (a + a') s₀ C' fun w => L (f w) (g w)) ∧
    (∀ g, Set.EqOn f g {w | w.re < s₁} → ExpBoundedOnLeftHalfPlane a s₀ C g) ∧
    ∀ b : ℝ, 0 < b → ∃ C', ExpBoundedOnLeftHalfPlane (a * b) (s₀ / b) C' fun w => f (b * w)) ∧
  (∀ b : ℝ, ∃ C, ExpBoundedOnLeftHalfPlane b s₀ C fun w : ℂ => Real.exp (b * w.re)) ∧
  (∀ y, ∃ C, ExpBoundedOnLeftHalfPlane 0 s₀ C fun w : ℂ => torusExp y w.im) ∧
  (∀ (b : ℝ) y, ∃ C, ExpBoundedOnLeftHalfPlane 0 s₀ C (fun w : ℂ => fieldSymmetryAction (rotationLift (b * w.im) (torusExp y w.im)))) ∧
  ∀ b : ℝ, ∃ C, ExpBoundedOnLeftHalfPlane 0 s₀ C (fun w : ℂ => Real.cos (b * w.im)) ∧ ExpBoundedOnLeftHalfPlane 0 s₀ C fun w : ℂ => Real.sin (b * w.im)

def PeriodicMeanZeroL2DerivBoundAndSupBound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ f : ℝ → E, ContDiff ℝ 1 f → (∀ θ, f (θ + 2 * Real.pi) = f θ) →
  ((∫ θ in (0 : ℝ)..2 * Real.pi, f θ) = 0 →
    ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f θ‖ ^ 2 ≤ ∫ θ in (0 : ℝ)..2 * Real.pi, ‖deriv f θ‖ ^ 2) ∧
  ∀ θ₀, ‖f θ₀‖ ^ 2 ≤ 2 * (∫ θ in (0 : ℝ)..2 * Real.pi, ‖f θ‖ ^ 2) + ∫ θ in (0 : ℝ)..2 * Real.pi, ‖deriv f θ‖ ^ 2

def CircleMeanDeviationL2Decay : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ J : E →L[ℝ] E, IsOrthogonalComplexStructure J →
  ∀ (f : ℂ → E) (a β s₀ s₁ : ℝ) (C C' : ℕ → ℝ), a < 1 → 0 < β → β < 1 → s₀ < s₁ →
  ContDiffOn ℝ ∞ f {w | w.re < s₁} → (∀ w : ℂ, w.re < s₁ → f (w + 2 * Real.pi * Complex.I) = f w) →
  ExpBoundedOnLeftHalfPlane (-a) s₀ C f → ExpBoundedOnLeftHalfPlane β s₀ C' (dbar J f) →
  ∃ K, ∀ s ≤ s₀, ∫ θ in (0 : ℝ)..2 * Real.pi,
    ‖f (s + θ * Complex.I) - (2 * Real.pi)⁻¹ • ∫ φ in (0 : ℝ)..2 * Real.pi, f (s + φ * Complex.I)‖ ^ 2 ≤
      K * Real.exp (2 * β * s)

def ExpBoundSubConstOfDbarBound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ J : E →L[ℝ] E, IsOrthogonalComplexStructure J →
  ∀ (f : ℂ → E) (a β s₀ s₁ : ℝ) (C C' : ℕ → ℝ), a < 1 → 0 < β → β < 1 → s₀ < s₁ →
  ContDiffOn ℝ ∞ f {w | w.re < s₁} → (∀ w : ℂ, w.re < s₁ → f (w + 2 * Real.pi * Complex.I) = f w) →
  ExpBoundedOnLeftHalfPlane (-a) s₀ C f → ExpBoundedOnLeftHalfPlane β s₀ C' (dbar J f) → ∃ c C'', ExpBoundedOnLeftHalfPlane β s₀ C'' fun w => f w - c

def ScaledBigOSubConstOfDbarBound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ J : E →L[ℝ] E, IsOrthogonalComplexStructure J →
  ∀ (f : ℂ → E) (a β ρ : ℝ), a < 1 → 0 < β → β < 1 → 0 < ρ →
  ScaledDerivBigONearOrigin (-a) ρ f → ScaledDerivBigONearOrigin (β - 1) ρ (dbar J f) → ∃ c, ScaledDerivBigONearOrigin β ρ fun z => f z - c

def RadialMomentIntegralBounds : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A],
  ∀ (a ρ : ℝ) (k : ℕ) (f : ℂ → A), 0 < ρ → -1 < a + k → ScaledDerivBigONearOrigin a ρ f →
  ScaledDerivBigONearOrigin a ρ (radialMomentIntegral k f) ∧ (∀ z ∈ puncturedDisc (2 * ρ), derivAlongReal (radialMomentIntegral k f) z = radialMomentIntegral (k + 1) (derivAlongReal f) z ∧
    derivAlongImag (radialMomentIntegral k f) z = radialMomentIntegral (k + 1) (derivAlongImag f) z ∧
    ∀ c : A, radialMomentIntegral k (fun x => f x + c) z = radialMomentIntegral k f z + ((k : ℝ) + 1)⁻¹ • c) ∧ radialIntegral 0 f = radialMomentIntegral 1 f

def DerivsConstPlusBigOCalculus : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A],
  ∀ (A' : Type) [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A'],
  ∀ (A'' : Type) [NormedAddCommGroup A''] [NormedSpace ℝ A''] [FiniteDimensional ℝ A''],
  ∀ (β ρ : ℝ), 0 < β → β < 1 → 0 < ρ → ∀ j : ℕ,
  (∀ f : ℂ → A, ContDiffOn ℝ ∞ f (ball 0 (2 * ρ)) → DerivsConstPlusBigOUpTo β ρ j f) ∧
  ∀ f : ℂ → A, DerivsConstPlusBigOUpTo β ρ j f → ScaledDerivBigONearOrigin 0 ρ f ∧ DerivsConstPlusBigOUpTo β ρ 0 f ∧ (∀ i ≤ j, DerivsConstPlusBigOUpTo β ρ i f) ∧
    (∀ g, Set.EqOn f g (puncturedDisc (2 * ρ)) → DerivsConstPlusBigOUpTo β ρ j g) ∧ (∀ g, DerivsConstPlusBigOUpTo β ρ j g → DerivsConstPlusBigOUpTo β ρ j fun z => f z + g z) ∧
    (∀ L : A →L[ℝ] A', DerivsConstPlusBigOUpTo β ρ j fun z => L (f z)) ∧
    (∀ (L : A →L[ℝ] A' →L[ℝ] A'') (g : ℂ → A'), DerivsConstPlusBigOUpTo β ρ j g → DerivsConstPlusBigOUpTo β ρ j fun z => L (f z) (g z)) ∧
    ∀ k : ℕ, DerivsConstPlusBigOUpTo β ρ j (radialMomentIntegral k f)

def DerivsConstPlusBigOSuccOfDbar : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ J : E →L[ℝ] E, IsOrthogonalComplexStructure J →
  ∀ (β ρ : ℝ), 0 < β → β < 1 → 0 < ρ → ∀ (j : ℕ) (f : ℂ → E),
  DerivsConstPlusBigOUpTo β ρ j f → DerivsConstPlusBigOUpTo β ρ j (dbar J f) → DerivsConstPlusBigOUpTo β ρ (j + 1) f

def ExtendsSmoothlyOfDerivsConstPlusBigO : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A],
  ∀ (β ρ : ℝ), 0 < β → β < 1 → 0 < ρ → ∀ f : ℂ → A, (∀ j, DerivsConstPlusBigOUpTo β ρ j f) → ExtendsSmoothlyOverOrigin (2 * ρ) f

def RemovableSingularityQuadraticSystem : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ J : E →L[ℝ] E, IsOrthogonalComplexStructure J →
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A],
  ∀ (B₁ B₂ : A →L[ℝ] E →L[ℝ] E) (G : E →L[ℝ] E →L[ℝ] A) (H : E →L[ℝ] E →L[ℝ] E)
  (β ρ : ℝ) (f : ℂ → E) (a b : ℂ → A), 0 < β → β < 1 → 0 < ρ → DerivsConstPlusBigOUpTo β ρ 0 f →
  (∀ z ∈ puncturedDisc (2 * ρ), a z = -z.im • radialIntegral 0 (fun x => G (f x) (f x)) z ∧ b z = z.re • radialIntegral 0 (fun x => G (f x) (f x)) z ∧
    dbar J f z = B₁ (a z) (f z) + B₂ (b z) (f z) + H (f z) (f z)) →
  ExtendsSmoothlyOverOrigin (2 * ρ) f ∧ ExtendsSmoothlyOverOrigin (2 * ρ) a ∧ ExtendsSmoothlyOverOrigin (2 * ρ) b

def RadialGaugeFormulaOnPuncturedDisc : Prop := ∀ (ρ ε β : ℝ) (a b : ℂ → GaugeAlgebra), 0 < ρ → 0 < ε → -2 < β → ScaledDerivBigONearOrigin (ε - 1) ρ a → ScaledDerivBigONearOrigin (ε - 1) ρ b →
  ScaledDerivBigONearOrigin β ρ (curvatureComponent a b) → (∀ z ∈ puncturedDisc (2 * ρ), z.re • a z + z.im • b z = 0) →
  ∀ z ∈ puncturedDisc (2 * ρ), a z = -z.im • radialIntegral 0 (curvatureComponent a b) z ∧ b z = z.re • radialIntegral 0 (curvatureComponent a b) z

def LinearFirstOrderSystemExtension : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A],
  ∀ (ρ : ℝ) (G : ℂ → A) (L₁ L₂ : ℂ → A →L[ℝ] A), 0 < ρ → ContDiffOn ℝ ∞ G (puncturedDisc (2 * ρ)) →
  (∃ C, ∀ z ∈ puncturedDisc (2 * ρ), ‖G z‖ ≤ C) → (∀ z ∈ puncturedDisc (2 * ρ), derivAlongReal G z = L₁ z (G z) ∧ derivAlongImag G z = L₂ z (G z)) →
  (ScaledDerivBigONearOrigin (-1) ρ L₁ → ScaledDerivBigONearOrigin (-1) ρ L₂ → ScaledDerivBigONearOrigin 0 ρ G) ∧
  (ContDiffOn ℝ ∞ L₁ (ball 0 (2 * ρ)) → ContDiffOn ℝ ∞ L₂ (ball 0 (2 * ρ)) → ExtendsSmoothlyOverOrigin (2 * ρ) G)

def PeriodicLoopNullhomotopicModTorus : Prop := ∀ l : ℝ → GaugeAmbientAlgebra 2 2, ContDiff ℝ ∞ l → (∀ θ, l θ ∈ unitary (GaugeAmbientAlgebra 2 2)) →
  (∀ θ, l (θ + Real.pi) = l θ) → ∃ (a b : ℤ) (L : ℂ → GaugeAmbientAlgebra 2 2), IsSmoothUnitaryGauge Set.univ L ∧
    (∀ w, L (w + Real.pi * Complex.I) = L w) ∧ (∀ w : ℂ, w.re ≤ 0 → L w = 1) ∧
    ∀ w : ℂ, 1 ≤ w.re → L w * torusExp ![0, 0, 2 * a, 2 * b] w.im = l w.im

def GaugeStabilizerRigidity : Prop := ∀ (m : WarpedMetric) (U : Set ℂ) (s : ℂ → GaugeAmbientAlgebra 2 2) (c : ℂ → FieldSpace), m.IsSmoothPositiveOn U → IsPreconnected U → IsSmoothUnitaryGauge U s →
  ContDiffOn ℝ ∞ c U → (∀ z ∈ U, planarGaugeAction m s c z = c z) → ∀ z₀ ∈ U, s z₀ ∈ actionKernel → ∀ z ∈ U, s z = s z₀

def ExistsRadialGaugeOnPlane : Prop := ∀ a b : ℂ → GaugeAlgebra, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → ∃ g, IsSmoothUnitaryGauge Set.univ g ∧ g 0 = 1 ∧
  ∀ z : ℂ, z.re • gaugeTransformComponent g a 1 z + z.im • gaugeTransformComponent g b Complex.I z = 0

def AwayFromOriginCalculus : Prop :=
  ∀ (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A],
  ∀ (A' : Type) [NormedAddCommGroup A'] [NormedSpace ℝ A'] [FiniteDimensional ℝ A'],
  ∀ (A'' : Type) [NormedAddCommGroup A''] [NormedSpace ℝ A''] [FiniteDimensional ℝ A''],
  (∀ f : ℂ → A, ContDiffOn ℝ ∞ f puncturedPlane → AllDerivsWeightedL2AwayFromOrigin f → AllDerivsBoundedAwayFromOrigin f ∧ Tendsto f (cocompact ℂ) (𝓝 0) ∧
    AllDerivsWeightedL2AwayFromOrigin (derivAlongReal f) ∧ AllDerivsWeightedL2AwayFromOrigin (derivAlongImag f) ∧ (∀ g, Set.EqOn f g puncturedPlane → AllDerivsWeightedL2AwayFromOrigin g) ∧
    (∀ g, ContDiffOn ℝ ∞ g puncturedPlane → AllDerivsWeightedL2AwayFromOrigin g → AllDerivsWeightedL2AwayFromOrigin fun z => f z + g z) ∧ (∀ L : A →L[ℝ] A', AllDerivsWeightedL2AwayFromOrigin fun z => L (f z)) ∧
    (∀ (L : A →L[ℝ] A' →L[ℝ] A'') (g : ℂ → A'), ContDiffOn ℝ ∞ g puncturedPlane → AllDerivsBoundedAwayFromOrigin g → AllDerivsWeightedL2AwayFromOrigin fun z => L (f z) (g z)) ∧
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ Tendsto (fun n => r n *
      ∫ θ in (0 : ℝ)..Real.pi, ‖f (r n * Complex.exp (θ * Complex.I))‖) atTop (𝓝 0)) ∧
  (∀ (f g : ℂ → A) (R d : ℝ), ContDiffOn ℝ ∞ f puncturedPlane → 0 ≤ d → (∀ z : ℂ, R < ‖z‖ → f z = g z) →
    (∀ j, ∃ R' C, ExpWeightedDerivL2BoundOutsideBall R' d j C g) → AllDerivsWeightedL2AwayFromOrigin f) ∧
  (∀ (f : ℂ → A) (g : ℂ → A') (K R : ℝ), ContinuousOn f puncturedPlane → ContinuousOn g puncturedPlane → (∃ C, WeightedL2BoundAwayFromOrigin 0 0 C g) →
    (∀ z : ℂ, R ≤ ‖z‖ → ‖f z‖ ≤ K * ‖g z‖) → ∃ C, WeightedL2BoundAwayFromOrigin 0 0 C f) ∧
  (∀ (f : ℂ → A) (g : ℂ → A'), ContDiffOn ℝ ∞ f puncturedPlane → ContDiffOn ℝ ∞ g puncturedPlane → AllDerivsBoundedAwayFromOrigin f → AllDerivsBoundedAwayFromOrigin g →
    AllDerivsBoundedAwayFromOrigin (fun z => (f z, g z)) ∧ (∀ L : A →L[ℝ] A' →L[ℝ] A'', AllDerivsBoundedAwayFromOrigin fun z => L (f z) (g z)) ∧
    ∀ G : A → A'', ContDiff ℝ ∞ G → AllDerivsBoundedAwayFromOrigin fun z => G (f z)) ∧
  ∀ (G : ℂ → A) (l : A) (L₁ L₂ : ℂ → A →L[ℝ] A), ContDiffOn ℝ ∞ G puncturedPlane → ContDiffOn ℝ ∞ L₁ puncturedPlane → ContDiffOn ℝ ∞ L₂ puncturedPlane →
    (∃ C, ∀ z ∈ puncturedPlane, ‖G z‖ ≤ C) → (∃ C, WeightedL2BoundAwayFromOrigin 0 0 C fun z => G z - l) → AllDerivsWeightedL2AwayFromOrigin L₁ → AllDerivsWeightedL2AwayFromOrigin L₂ →
    (∀ z ∈ puncturedPlane, derivAlongReal G z = L₁ z (G z) ∧ derivAlongImag G z = L₂ z (G z)) → AllDerivsBoundedAwayFromOrigin G ∧ AllDerivsWeightedL2AwayFromOrigin fun z => G z - l
end MonopoleEquations
