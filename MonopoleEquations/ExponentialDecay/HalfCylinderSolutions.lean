import MonopoleEquations.RadialAndCylinderGauges.CylinderChartDecay
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PlanarFieldEquations
def leftHalfPlane (s₁ : ℝ) : Set ℂ := {w | w.re < s₁}
def sliceSqNormIntegral {E : Type} [NormedAddCommGroup E] (f : ℂ → E) (s : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..Real.pi, ‖f (s + θ * Complex.I)‖ ^ 2
def twistedDerivAlongImag {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (Y : E →L[ℝ] E) (f : ℂ → E) (w : ℂ) : E :=
  derivAlongImag f w - Y (f w)
structure IsCompatibleTwist {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (J Y n : E →L[ℝ] E) : Prop where
  isOrthogonalComplexStructure : IsOrthogonalComplexStructure J
  inner_skew : ∀ v w, ⟪Y v, w⟫ = -⟪v, Y w⟫
  inner_twist_twist : ∀ v w, ⟪n v, n w⟫ = ⟪v, w⟫
  complexStructure_comm : ∀ v, J (Y v) = Y (J v)
def IsTwistPeriodic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : E →L[ℝ] E) (s₁ : ℝ) (f : ℂ → E) : Prop :=
  ∀ w ∈ leftHalfPlane s₁, f w = n (f (w + Real.pi * Complex.I))
def cylinderTwist : SpinGaugeMonoid 2 2 := (-1, -1, imaginaryUnitGauge)
def shiftedPotentialIm (τ : ℝ) (y : Fin 4 → ℝ) (u : ℂ → FieldSpace) (w : ℂ) : GaugeAlgebra := potentialIm (cylinderMetric τ) u w + torusVector y
def fiberPotentials (u : ℂ → FieldSpace) (w : ℂ) : GaugeAlgebra × GaugeAlgebra := (firstFiberPotential u w, secondFiberPotential u w)
structure IsHalfCylinderSolution (t₀ t' τ : ℝ) (y : Fin 4 → ℝ) (u : ℂ → FieldSpace) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ u (leftHalfPlane (1 / 2))
  fieldEquations_eq_zero : ∀ w ∈ leftHalfPlane (1 / 2), fieldEquations (doubletCouplings t₀ t') (cylinderMetric τ) u w = 0
  isTwistPeriodic : IsTwistPeriodic (fieldSymmetryAction cylinderTwist) (1 / 2) u
  potentialRe_eq_zero : ∀ w ∈ leftHalfPlane (1 / 2), potentialRe (cylinderMetric τ) u w = 0
  exists_expBoundedOnLeftHalfPlane : ∃ C, ExpBoundedOnLeftHalfPlane (1 / 10) 0 C (shiftedPotentialIm τ y u) ∧ ExpBoundedOnLeftHalfPlane (-(1 / 10)) 0 C (fiberPotentials u) ∧ ExpBoundedOnLeftHalfPlane (-(coneExponent τ / 2)) 0 C (spinorField u)
def adjointCovDerivAngular (m : WarpedMetric) (c : ℂ → FieldSpace) (f : ℂ → GaugeAlgebra) (z : ℂ) : GaugeAlgebra := z.re • adjointCovDerivIm m c f z - z.im • adjointCovDerivRe m c f z
end PlanarFieldEquations
open PlanarFieldEquations

def SpinorSpectralGap : Prop := ∀ τ y, AdmissibleExponentsAt τ y → ∀ φ : ℝ → MatterSpace, ContDiff ℝ 1 φ →
  (∀ θ, φ θ = -bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge (φ (θ + Real.pi))) →
  (coneExponent τ / 2) ^ 2 * ∫ θ in (0 : ℝ)..Real.pi, ‖φ θ‖ ^ 2 ≤
    ∫ θ in (0 : ℝ)..Real.pi, ‖deriv φ θ - infinitesimalRepresentation (torusVector y) (φ θ)‖ ^ 2
def HiggsSpectralGap : Prop := ∀ τ y, AdmissibleExponentsAt τ y → ∀ φ ψ : ℝ → GaugeAlgebra, ContDiff ℝ 2 φ →
  (∀ θ, φ θ = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (φ (θ + Real.pi))) → (∀ θ, ψ θ = deriv φ θ - InfinitesimalGaugeAlgebra.bracket (torusVector y) (φ θ)) →
  (1 / 2) ^ 2 * ∫ θ in (0 : ℝ)..Real.pi, ‖ψ θ‖ ^ 2 ≤
    ∫ θ in (0 : ℝ)..Real.pi, ‖deriv ψ θ - InfinitesimalGaugeAlgebra.bracket (torusVector y) (ψ θ)‖ ^ 2
def CircleNormSqSecondDerivBound : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (J Y n : E →L[ℝ] E) (s₁ : ℝ) (f ρ : ℂ → E), IsCompatibleTwist J Y n → (∀ v, n (J v) = J (n v)) →
  ContDiffOn ℝ ∞ f (leftHalfPlane s₁) → ContDiffOn ℝ ∞ ρ (leftHalfPlane s₁) → IsTwistPeriodic n s₁ f →
  (∀ w ∈ leftHalfPlane s₁, derivAlongReal f w = J (twistedDerivAlongImag Y f w) + ρ w) →
  ContDiffOn ℝ 2 (sliceSqNormIntegral f) (Set.Iio s₁) ∧ ∀ s < s₁,
    |deriv (sliceSqNormIntegral f) s| ≤ 2 * √(sliceSqNormIntegral f s) * √(sliceSqNormIntegral (derivAlongReal f) s) ∧
    4 * sliceSqNormIntegral (twistedDerivAlongImag Y f) s - 6 * √(sliceSqNormIntegral (twistedDerivAlongImag Y f) s) * √(sliceSqNormIntegral ρ s) - 2 * √(sliceSqNormIntegral f s) * √(sliceSqNormIntegral (derivAlongReal ρ) s) ≤
      deriv (deriv (sliceSqNormIntegral f)) s
def SharpDecayOnHalfCylinder : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (J Y n : E →L[ℝ] E) (g C₁ : ℝ) (f : ℂ → E) (Z : ℂ → E →L[ℝ] E), IsCompatibleTwist J Y n →
  (∀ v, n (J v) = J (n v)) → 1 / 3 ≤ g → g ≤ 1 → ContDiffOn ℝ ∞ f (leftHalfPlane 0) → ContDiffOn ℝ ∞ Z (leftHalfPlane 0) →
  IsTwistPeriodic n 0 f → (∀ w ∈ leftHalfPlane 0, derivAlongReal f w = J (twistedDerivAlongImag Y f w) + Z w (f w)) →
  (∀ w ∈ leftHalfPlane (-1), ‖Z w‖ ≤ C₁ * Real.exp (w.re / 2) ∧ ‖derivAlongReal Z w‖ ≤ C₁ * Real.exp (w.re / 2) ∧ ‖f w‖ ≤ C₁) →
  (∀ s < 0, g ^ 2 * sliceSqNormIntegral f s ≤ sliceSqNormIntegral (twistedDerivAlongImag Y f) s) →
  ∃ C, ∀ s ≤ -2, sliceSqNormIntegral f s ≤ C * Real.exp (2 * g * s)
def DecayWithDecayingSource : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
  ∀ (J Y n : E →L[ℝ] E) (C₁ : ℝ) (f ρ : ℂ → E), IsCompatibleTwist J Y n →
  (∀ v, n (J v) = J (n v)) → ContDiffOn ℝ ∞ f (leftHalfPlane 0) → ContDiffOn ℝ ∞ ρ (leftHalfPlane 0) → IsTwistPeriodic n 0 f →
  (∀ w ∈ leftHalfPlane 0, derivAlongReal f w = J (twistedDerivAlongImag Y f w) + ρ w) →
  (∀ s < -1, sliceSqNormIntegral ρ s ≤ C₁ * Real.exp (2 * s / 3) ∧ sliceSqNormIntegral (derivAlongReal ρ) s ≤ C₁ * Real.exp (2 * s / 3) ∧
    sliceSqNormIntegral f s ≤ C₁ * Real.exp (-(s / 5))) →
  (∀ s < 0, (1 / 2) ^ 2 * sliceSqNormIntegral f s ≤ sliceSqNormIntegral (twistedDerivAlongImag Y f) s) →
  ∃ C, ∀ s ≤ -2, sliceSqNormIntegral f s ≤ C * Real.exp (2 * s / 3)
def CylinderFrameFormulas : Prop := ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ c : ℂ → FieldSpace, ∀ w : ℂ,
  potentialRe (cylinderMetric τ) (toCylinderFrame c) w = (Complex.exp w).re • potentialRe (warpedMetric τ) c (Complex.exp w) +
    (Complex.exp w).im • potentialIm (warpedMetric τ) c (Complex.exp w) ∧
  potentialIm (cylinderMetric τ) (toCylinderFrame c) w = (Complex.exp w).re • potentialIm (warpedMetric τ) c (Complex.exp w) -
    (Complex.exp w).im • potentialRe (warpedMetric τ) c (Complex.exp w) ∧
  fiberPotentials (toCylinderFrame c) w = fiberPotentials c (Complex.exp w) ∧ spinorField (toCylinderFrame c) w = bifundamentalDoubletFirstRep.quaternionMul (quaternionExpJ (-w.im / 2)) (spinorField c (Complex.exp w)) ∧
  (c (Complex.exp w) = fieldSymmetryAction negationLift (c (-Complex.exp w)) →
    toCylinderFrame c w = fieldSymmetryAction cylinderTwist (toCylinderFrame c (w + Real.pi * Complex.I))) ∧
  (∀ v : FieldSpace, (∀ i, (fieldSymmetryAction cylinderTwist v).fst i = InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (v.fst i)) ∧ (fieldSymmetryAction cylinderTwist v).snd = -bifundamentalDoubletFirstRep.groupAction imaginaryUnitGauge v.snd) ∧
  (DifferentiableAt ℝ c (Complex.exp w) →
    adjointCovDerivIm (cylinderMetric τ) (toCylinderFrame c) (secondFiberPotential (toCylinderFrame c)) w = adjointCovDerivAngular (warpedMetric τ) c (secondFiberPotential c) (Complex.exp w))
def TemporalGaugeOnPuncturedDisc : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' →
  ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y c (s₁ : ℝ), 1 / 2 ≤ s₁ → WeightedConfiguration τ y c →
  (∀ z ∈ puncturedPlane, ‖z‖ < 2 → fieldEquations (doubletCouplings t₀ t') (warpedMetric τ) c z = 0) →
  ∃ g, IsSmoothUnitaryGauge (puncturedPlane ∩ ball 0 (Real.exp s₁)) g ∧ (∀ z ∈ puncturedPlane ∩ ball 0 (Real.exp s₁), g z * imaginaryUnitGauge = imaginaryUnitGauge * g (-z)) ∧
    (∀ j, ∃ C, ScaledDerivBoundNearOrigin (1 / 10) j C fun z => g z - 1) ∧
    (∀ w ∈ leftHalfPlane s₁, potentialRe (cylinderMetric τ) (toCylinderFrame (planarGaugeAction (warpedMetric τ) g c)) w = 0) ∧ IsHalfCylinderSolution t₀ t' τ y (toCylinderFrame (planarGaugeAction (warpedMetric τ) g c))
def ConnectionDecayOnHalfCylinder : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' →
  ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y u, IsHalfCylinderSolution t₀ t' τ y u →
  (∃ C, ExpBoundedOnLeftHalfPlane (coneExponent τ) 0 C (shiftedPotentialIm τ y u)) ∧
  ∀ C, ExpBoundedOnLeftHalfPlane 0 0 C (fiberPotentials u) → ExpBoundedOnLeftHalfPlane 0 0 C (spinorField u) → ∃ C', ExpBoundedOnLeftHalfPlane (2 * coneExponent τ) 0 C' (shiftedPotentialIm τ y u)
def SpinorBoundedOnHalfCylinder : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' →
  ∀ τ y u, AdmissibleExponentsAt τ y → IsHalfCylinderSolution t₀ t' τ y u → ∃ C, ExpBoundedOnLeftHalfPlane 0 0 C (spinorField u)
def HiggsBoundedOnHalfCylinder : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' →
  ∀ τ y u, AdmissibleExponentsAt τ y → IsHalfCylinderSolution t₀ t' τ y u → ∃ C, ExpBoundedOnLeftHalfPlane 0 0 C (fiberPotentials u) ∧
  ExpBoundedOnLeftHalfPlane (1 / 3) 0 C (twistedDerivAlongImag (InfinitesimalGaugeAlgebra.bracket (torusVector y)) (secondFiberPotential u))
def GaugeInvariantBoundsNearPuncture : Prop := ∀ t₀ t' : ℝ, 1 ≤ t₀ → 2 < t' →
  ∀ τ y c, AdmissibleExponentsAt τ y → WeightedConfiguration τ y c →
  (∀ z ∈ puncturedPlane, ‖z‖ < 2 → fieldEquations (doubletCouplings t₀ t') (warpedMetric τ) c z = 0) → ∃ C, ∀ z ∈ puncturedPlane, ‖z‖ ≤ 1 →
    ‖spinorField c z‖ ≤ C ∧ ‖firstFiberPotential c z‖ ≤ C ∧ ‖secondFiberPotential c z‖ ≤ C ∧ ‖adjointCovDerivAngular (warpedMetric τ) c (secondFiberPotential c) z‖ ≤ C * ‖z‖ ^ (1 / 3 : ℝ)
end MonopoleEquations
