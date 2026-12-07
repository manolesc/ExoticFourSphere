import MonopoleEquations.BubblingCompactness.ConcentrationCompactnessStatements
import MonopoleEquations.ConnectionsAndCurvature.InversionChartsAndClutching
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def shadowRays (q : RealFourSpace) (S : Set RealFourSpace) : Set RealFourSpace := {y | ∃ p ∈ S, ∃ σ : ℝ, 0 ≤ σ ∧ y = p + σ • (p - q)}

def IsGenericCenter (q : RealFourSpace) (S : Set RealFourSpace) : Prop :=
  q ∉ S ∧ ∀ p ∈ S, ∀ p' ∈ S, p ≠ p' → Disjoint (shadowRays q {p}) (shadowRays q {p'})

def ShadowRaysGeometry : Prop := ∀ (U S : Set RealFourSpace), IsOpen U → Convex ℝ U → U.Nonempty → S.Finite →
  (∀ q, IsClosed (shadowRays q S) ∧ Dense (shadowRays q S)ᶜ ∧ S ⊆ shadowRays q S ∧
    (q ∈ U → q ∉ S → StarConvex ℝ q (U \ shadowRays q S))) ∧
  ∃ q ∈ U, ∃ q' ∈ U, IsGenericCenter q S ∧ IsGenericCenter q' S ∧ shadowRays q S ∩ shadowRays q' S = S ∧
    Dense (shadowRays q S ∪ shadowRays q' S)ᶜ

def SmoothExtensionAcrossShadowRays : Prop := ∀ (U S Z : Set RealFourSpace), IsOpen U → S.Finite →
  (Z = S ∨ ∃ q, IsGenericCenter q S ∧ Z = shadowRays q S) →
  (∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (f : RealFourSpace → W),
    ContDiffOn ℝ ∞ f (U \ Z) →
    (∀ x ∈ U, ∃ ρ > 0, ∀ k, ∃ C, ∀ y ∈ ball x ρ \ Z, ‖iteratedFDeriv ℝ k f y‖ ≤ C) →
    ∃ g : RealFourSpace → W, ContDiffOn ℝ ∞ g U ∧ EqOn g f (U \ Z)) ∧
  ∀ (r s : ℕ) (e : Frame) (A A' : GaugePotential r s) (t : RealFourSpace → GaugeAmbientAlgebra r s), e.IsSmoothOn U →
    ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ A' U → IsSmoothUnitaryOn t (U \ Z) →
    EqOn A' (gaugeTransform e t A) (U \ Z) →
    ∃ t', IsSmoothUnitaryOn t' U ∧ EqOn t' t (U \ Z) ∧ EqOn A' (gaugeTransform e t' A) U

def EventuallyJetBoundedPunctured {ι : Type} (P : QuaternionicRepresentation r s V) (l : Filter ι) (D : ι → LocalConfiguration r s V) (S : Set RealFourSpace) : Prop :=
  ∀ z ∈ S, ∃ R > 0, ∀ d, ∃ t, ∀ y ∈ ball z R \ {z}, ∀ᶠ n in l, (D n).FieldJetBound P d y t

def GaugeLimitOffFiniteSet : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι)
  (D : ι → LocalConfiguration r s V) (U S : Set RealFourSpace) (e' : Frame), Convex ℝ U → S.Finite → e'.IsSmoothOn U →
  EventuallySmoothLocally l D (U \ S) → TendstoSmoothLocally (l : Filter ι) (U \ S) (fun n => (D n).frame) e' → EventuallyJetBoundedLocally P l D (U \ S) →
  EventuallyJetBoundedPunctured P l D (S ∩ U) →
  ∃ g A' Φ', ContDiffOn ℝ ∞ A' U ∧ ContDiffOn ℝ ∞ Φ' U ∧ ConvergesAfterGauge P l D g ⟨U \ S, e', A', Φ'⟩

def ConcentrationEnergyLowerBound : Prop := ∀ (K : ℝ) (C : ℕ → ℝ → ℝ), ∃ ε > 0, ∀ (ι : Type) (l : Ultrafilter ι)
  (e : ι → Frame) (j : ι → ℕ → RealFourSpace → ℝ) (U : Set RealFourSpace) (e' : Frame), JetDensityFamily C l e j U e' →
  (∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in (l : Filter ι), FrameBoundedOn (e n) (ball x ρ) 2 K) →
  (∀ x ∈ concentrationSet l (fun n => j n 0) U, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in (l : Filter ι),
    ε < ∫ y in ball x ρ, j n 0 y) ∧
  ((∃ E : ℝ, ∀ Q ⊆ U, IsCompact Q → ∀ᶠ n in (l : Filter ι), (∫ y in Q, j n 0 y) ≤ E) →
    (concentrationSet l (fun n => j n 0) U).Finite)

def EnergyMeasureFiniteAtoms : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι)
  (D : ι → LocalConfiguration r s V) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (U : Set RealFourSpace) (S : Finset RealFourSpace) (e' : Frame)
  (A' : GaugePotential r s) (Φ' : RealFourSpace → V), e'.IsSmoothOn U → ContDiffOn ℝ ∞ A' U →
  ConvergesAfterGauge P l D g ⟨U \ S, e', A', Φ'⟩ →
  (∀ z ∈ S, z ∈ U ∧ ∃ R κ E, BoundedEnergyOnBall l D z R e' κ E) →
  ∃ m : RealFourSpace → GaugeFactor r s → ℕ, (∀ z f, f.isRight → m z f = 0) ∧
    (∀ z ∈ S, m z = 0 → z ∉ concentrationSet l (fun n => (D n).fieldStrengthNormSq) U) ∧
    ∀ φ : RealFourSpace → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ U → ∀ f,
      Tendsto (fun n => ∫ y, φ y * (factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y)) l
        (𝓝 (∫ y, φ y * (factorNormSq f (selfDualFieldStrength e' A' y) * e'.volumeDensity y))) ∧
      Tendsto (fun n => ∫ y, φ y * (factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y)) l
        (𝓝 ((∫ y, φ y * (factorNormSq f (antiSelfDualFieldStrength e' A' y) * e'.volumeDensity y)) +
          ∑ z ∈ S, 8 * Real.pi ^ 2 * m z f * φ z))

def flatFieldStrengthNormSq (A : GaugePotential r s) (y : RealFourSpace) : ℝ := ∑ i, ∑ j, ‖fieldStrength Frame.flat A y i j‖ ^ 2

def NegInvPullbackIsConformal : Prop := ∀ (r s : ℕ) (A : GaugePotential r s) (U : Set RealFourSpace), IsOpen U → ContDiffOn ℝ ∞ A U →
  (ContDiffOn ℝ ∞ quaternionNegInv {0}ᶜ ∧ ∀ y, quaternionNegInv (quaternionNegInv y) = y ∧ ‖quaternionNegInv y‖ = ‖y‖⁻¹) ∧
  ContDiffOn ℝ ∞ (pullbackPotential A quaternionNegInv (fderiv ℝ quaternionNegInv)) (quaternionNegInv ⁻¹' U \ {0}) ∧
  (∀ w ∈ quaternionNegInv ⁻¹' U \ {0}, ∀ f,
    factorNormSq f (selfDualFieldStrength Frame.flat (pullbackPotential A quaternionNegInv (fderiv ℝ quaternionNegInv)) w) =
      factorNormSq f (selfDualFieldStrength Frame.flat A (quaternionNegInv w)) / ‖w‖ ^ 8 ∧
    factorNormSq f (antiSelfDualFieldStrength Frame.flat (pullbackPotential A quaternionNegInv (fderiv ℝ quaternionNegInv)) w) =
      factorNormSq f (antiSelfDualFieldStrength Frame.flat A (quaternionNegInv w)) / ‖w‖ ^ 8 ∧
    flatFieldStrengthNormSq (pullbackPotential A quaternionNegInv (fderiv ℝ quaternionNegInv)) w = flatFieldStrengthNormSq A (quaternionNegInv w) / ‖w‖ ^ 8) ∧
  (∀ y ∈ U \ {0}, pullbackPotential (pullbackPotential A quaternionNegInv (fderiv ℝ quaternionNegInv)) quaternionNegInv (fderiv ℝ quaternionNegInv) y = A y) ∧
  ∀ (u : RealFourSpace → ℝ) (T : Set RealFourSpace), MeasurableSet T → (IntegrableOn u T ↔
    IntegrableOn (fun w => u (quaternionNegInv w) / ‖w‖ ^ 8) (quaternionNegInv ⁻¹' T)) ∧
    (∫ w in quaternionNegInv ⁻¹' T, u (quaternionNegInv w) / ‖w‖ ^ 8) = ∫ y in T, u y

def FiniteEnergyAntiSelfDualExtends : Prop := ∀ (r s : ℕ) (A : GaugePotential r s), ContDiff ℝ ∞ A → (∀ y, selfDualFieldStrength Frame.flat A y = 0) →
  Integrable (flatFieldStrengthNormSq A) → ∃ (g : RealFourSpace → GaugeAmbientAlgebra r s) (A₁ : GaugePotential r s), IsClutchingMap g ∧ ContDiff ℝ ∞ A₁ ∧
    ∀ y, y ≠ 0 → A y = gaugeTransform Frame.flat g (pullbackPotential A₁ quaternionNegInv (fderiv ℝ quaternionNegInv)) y

def CurvatureDecayAndChargeQuantization : Prop := ∀ (r s : ℕ) (A A₁ : GaugePotential r s) (g : RealFourSpace → GaugeAmbientAlgebra r s), ContDiff ℝ ∞ A →
  ContDiff ℝ ∞ A₁ → IsClutchingMap g →
  (∀ y, y ≠ 0 → A y = gaugeTransform Frame.flat g (pullbackPotential A₁ quaternionNegInv (fderiv ℝ quaternionNegInv)) y) →
  (∀ I : List (Fin 4), ∃ C : ℝ, ∀ i j y, ‖iteratedCovariantDerivAlong Frame.flat (adjointConnection A) I
    (fun x => fieldStrength Frame.flat A x i j) y‖ ≤ C / (1 + ‖y‖) ^ (4 + I.length)) ∧
  Integrable (flatFieldStrengthNormSq A) ∧
  (∀ f : GaugeFactor r s, ∃ n : ℤ, (f.isRight → n = 0) ∧ ∫ y, flatTopologicalChargeDensity f A y = 8 * Real.pi ^ 2 * n) ∧
  ((∀ y, selfDualFieldStrength Frame.flat A y = 0) → ∃ m : GaugeFactor r s → ℕ, (∀ f, f.isRight → m f = 0) ∧
    ∀ f, ∫ y, factorNormSq f (antiSelfDualFieldStrength Frame.flat A y) = 8 * Real.pi ^ 2 * m f)

def BubbleLimitExtendsAcrossInfinity : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι)
  (D : ι → LocalConfiguration r s V) (S : Set RealFourSpace) (E : ℝ), S.Finite → EventuallySmoothLocally l D Sᶜ →
  TendstoSmoothLocally (l : Filter ι) Sᶜ (fun n => (D n).frame) Frame.flat → EventuallyJetBoundedLocally P l D Sᶜ → EventuallyJetBoundedPunctured P l D S →
  (∀ y ∉ S, Tendsto (fun n => ‖selfDualFieldStrength (D n).frame (D n).potential y‖) l (𝓝 0)) →
  (∀ Q ⊆ Sᶜ, IsCompact Q → ∀ᶠ n in (l : Filter ι), (∫ y in Q, (D n).fieldStrengthNormSq y) ≤ E) →
  ∃ (u : ι → RealFourSpace → GaugeAmbientAlgebra r s) (A A₁ : GaugePotential r s) (Φ' : RealFourSpace → V) (g : RealFourSpace → GaugeAmbientAlgebra r s),
    ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ Φ' ∧ ContDiff ℝ ∞ A₁ ∧ IsClutchingMap g ∧
    ConvergesAfterGauge P l D u ⟨Sᶜ, Frame.flat, A, Φ'⟩ ∧ (∀ y, selfDualFieldStrength Frame.flat A y = 0) ∧
    (∀ y, y ≠ 0 → A y = gaugeTransform Frame.flat g (pullbackPotential A₁ quaternionNegInv (fderiv ℝ quaternionNegInv)) y) ∧
    (∫ y, flatFieldStrengthNormSq A y) ≤ E

end MonopoleEquations
