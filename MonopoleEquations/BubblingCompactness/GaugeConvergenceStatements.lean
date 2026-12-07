import MonopoleEquations.BubblingCompactness.LocalConfigurationEnergy
import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}

def EventuallySmoothLocally (l : Filter ι) (D : ι → LocalConfiguration r s V) (U : Set RealFourSpace) : Prop :=
  ∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in l, ((D n).restrict (ball x ρ)).IsSmooth

def EventuallyJetBoundedLocally (P : QuaternionicRepresentation r s V) (l : Filter ι) (D : ι → LocalConfiguration r s V) (U : Set RealFourSpace) : Prop :=
  ∀ x ∈ U, ∃ ρ > 0, ∀ d, ∃ t, ∀ᶠ n in l, ∀ y ∈ ball x ρ, (D n).FieldJetBound P d y t

def EventuallyUnitaryLocally (l : Filter ι) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (U : Set RealFourSpace) : Prop :=
  ∀ x ∈ U, ∃ ρ > 0, ∀ᶠ n in l, IsSmoothUnitaryOn (g n) (ball x ρ)

structure ConvergesAfterGauge (P : QuaternionicRepresentation r s V) (l : Filter ι) (D : ι → LocalConfiguration r s V) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s)
    (D' : LocalConfiguration r s V) : Prop where
  frame_isSmoothOn : D'.frame.IsSmoothOn D'.domain
  eventuallySmoothLocally : EventuallySmoothLocally l D D'.domain
  eventuallyUnitaryLocally : EventuallyUnitaryLocally l g D'.domain
  tendsto_frame : TendstoSmoothLocally l D'.domain (fun n => (D n).frame) D'.frame
  tendsto_potential : TendstoSmoothLocally l D'.domain (fun n => ((D n).applyGaugeTransform P (g n)).potential) D'.potential
  tendsto_spinor : TendstoSmoothLocally l D'.domain (fun n => ((D n).applyGaugeTransform P (g n)).spinor) D'.spinor

def GaugeInvariantsConverge : Prop := ForallRepresentation fun r s V _ _ P τ => ∀ (ι : Type) (l : Ultrafilter ι)
  (D : ι → LocalConfiguration r s V) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (D' : LocalConfiguration r s V), ConvergesAfterGauge P l D g D' → D'.IsSmooth ∧
  EventuallyJetBoundedLocally P l D D'.domain ∧ (∀ U ⊆ D'.domain, IsOpen U → ConvergesAfterGauge P l D g (D'.restrict U)) ∧
  (∀ h, IsSmoothUnitaryOn h D'.domain → ConvergesAfterGauge P l D (fun n x => h x * g n x) (D'.applyGaugeTransform P h)) ∧
  (∀ k, TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => (D n).jetNormSq P k) (D'.jetNormSq P k)) ∧
  (∀ f, TendstoSmoothLocally (l : Filter ι) D'.domain (fun n x => factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential x))
      (fun x => factorNormSq f (selfDualFieldStrength D'.frame D'.potential x)) ∧
    TendstoSmoothLocally (l : Filter ι) D'.domain (fun n x => factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential x))
      (fun x => factorNormSq f (antiSelfDualFieldStrength D'.frame D'.potential x))) ∧
  TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => iteratedCovariantDerivNormSq (D n).frame (P.gaugeConnection (D n).potential) 1 (D n).spinor)
    (iteratedCovariantDerivNormSq D'.frame (P.gaugeConnection D'.potential) 1 D'.spinor) ∧
  ∀ x ∈ D'.domain, Tendsto (fun n => ‖(D n).spinor x‖) l (𝓝 ‖D'.spinor x‖) ∧
    (∀ a, Tendsto (fun n => ‖(D n).curvatureResidual P τ a x‖) l (𝓝 ‖D'.curvatureResidual P τ a x‖)) ∧
    Tendsto (fun n => ‖P.chiralOperator (D n).frame (D n).potential (D n).spinor x‖) l (𝓝 ‖P.chiralOperator D'.frame D'.potential D'.spinor x‖) ∧
    Tendsto (fun n => ‖(D n).chiralSecondOrderResidual P x‖) l (𝓝 ‖D'.chiralSecondOrderResidual P x‖) ∧
    ∀ d t, (∀ᶠ n in (l : Filter ι), (D n).BackgroundJetBound P τ d x t) → D'.BackgroundJetBound P τ d x t

def StarConvexGaugeLimitExists : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι)
  (D : ι → LocalConfiguration r s V) (U : Set RealFourSpace) (q : RealFourSpace) (e' : Frame), e'.IsSmoothOn U → StarConvex ℝ q U →
  EventuallySmoothLocally l D U → TendstoSmoothLocally (l : Filter ι) U (fun n => (D n).frame) e' → EventuallyJetBoundedLocally P l D U →
  ∃ g A' Φ', ConvergesAfterGauge P l D g ⟨U, e', A', Φ'⟩ ∧ IsRadialGauge e' A' q U

def GaugeLimitsDifferByTransform : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι)
  (D : ι → LocalConfiguration r s V) (g g' : ι → RealFourSpace → GaugeAmbientAlgebra r s) (U : Set RealFourSpace) (e' : Frame) (A₁ A₂ : GaugePotential r s)
  (Φ₁ Φ₂ : RealFourSpace → V), ConvergesAfterGauge P l D g ⟨U, e', A₁, Φ₁⟩ → ConvergesAfterGauge P l D g' ⟨U, e', A₂, Φ₂⟩ →
  ∃ t, IsSmoothUnitaryOn t U ∧ TendstoSmoothLocally (l : Filter ι) U (fun n x => g n x * star (g' n x)) t ∧
    EqOn A₁ (gaugeTransform e' t A₂) U ∧ EqOn Φ₁ (fun x => P.groupAction (t x) (Φ₂ x)) U

def GaugeLimitPatching : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι)
  (D : ι → LocalConfiguration r s V) (g g' : ι → RealFourSpace → GaugeAmbientAlgebra r s) (U U' : Set RealFourSpace) (e' : Frame) (A : GaugePotential r s)
  (Φ : RealFourSpace → V), ConvergesAfterGauge P l D g ⟨U, e', A, Φ⟩ → ConvergesAfterGauge P l D g' ⟨U', e', A, Φ⟩ →
  TendstoSmoothLocally (l : Filter ι) (U ∩ U') (fun n x => g n x * star (g' n x)) (fun _ => 1) →
  ∃ u, ConvergesAfterGauge P l D u ⟨U ∪ U', e', A, Φ⟩

def GaugeTransformExtendsAcrossRay : Prop := ∀ (r s : ℕ) (e : Frame) (U : Set RealFourSpace) (q : RealFourSpace) (A A' : GaugePotential r s)
  (t : RealFourSpace → GaugeAmbientAlgebra r s), e.IsSmoothOn U → ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ A' U →
  IsSmoothUnitaryOn t (U \ negRay q) → EqOn A' (gaugeTransform e t A) (U \ negRay q) →
  ∃ t', IsSmoothUnitaryOn t' U ∧ EqOn t' t (U \ negRay q) ∧ EqOn A' (gaugeTransform e t' A) U

def PuncturedBallLimitAt (z : RealFourSpace) : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι)
  (D : ι → LocalConfiguration r s V) (e' : Frame) (R : ℝ), 0 < R →
  e'.IsSmoothOn (ball z R) → EventuallySmoothLocally l D (ball z R \ {z}) →
  TendstoSmoothLocally (l : Filter ι) (ball z R \ {z}) (fun n => (D n).frame) e' → EventuallyJetBoundedLocally P l D (ball z R \ {z}) →
  (∀ d, ∃ t, ∀ y ∈ ball z R \ {z}, ∀ᶠ n in (l : Filter ι), (D n).FieldJetBound P d y t) →
  ∃ g A' Φ', ContDiffOn ℝ ∞ A' (ball z (R / 2)) ∧ ContDiffOn ℝ ∞ Φ' (ball z (R / 2)) ∧
    ConvergesAfterGauge P l D g ⟨ball z (R / 2) \ {z}, e', A', Φ'⟩

def PuncturedBallLimitAtZero : Prop := PuncturedBallLimitAt 0

def PuncturedBallLimitEverywhere : Prop := ∀ z, PuncturedBallLimitAt z

def AnnulusIntegralSmall : Prop := ∀ (ι : Type) (l : Ultrafilter ι) (u : ι → RealFourSpace → ℝ) (z : ι → RealFourSpace) (c : ι → ℝ)
  (S : ι → Set RealFourSpace) (E : ℝ),
  (∀ᶠ n in (l : Filter ι), 0 < c n ∧ MeasurableSet (S n) ∧ IntegrableOn (u n) (S n) ∧
    (∀ y ∈ S n, 0 ≤ u n y) ∧ (∫ y in S n, u n y) ≤ E) → ∀ ε > 0,
  (∃ b₀ > 0, ∀ a > 0, ∀ᶠ n in (l : Filter ι), (∫ y in annulus (z n) (a * c n) (b₀ * c n) ∩ S n, u n y) ≤ ε) ∧
  (∃ a₀ > 0, ∀ b > 0, ∀ᶠ n in (l : Filter ι), (∫ y in annulus (z n) (a₀ * c n) (b * c n) ∩ S n, u n y) ≤ ε)

def ConcentrationSetFinite : Prop := ∀ (ι : Type) (l : Ultrafilter ι) (u : ι → RealFourSpace → ℝ) (S : ι → Set RealFourSpace) (E ε : ℝ),
  0 < ε → (∀ᶠ n in (l : Filter ι), MeasurableSet (S n) ∧ IntegrableOn (u n) (S n) ∧
    (∀ y ∈ S n, 0 ≤ u n y) ∧ (∫ y in S n, u n y) ≤ E) →
  {x | ∀ ρ > 0, ∀ᶠ n in (l : Filter ι), ε < ∫ y in ball x ρ ∩ S n, u n y}.Finite

def LocalConfiguration.fieldStrengthNormSq (D : LocalConfiguration r s V) (x : RealFourSpace) : ℝ := ∑ i, ∑ j, ‖D.fieldStrengthComponent i j x‖ ^ 2

structure BoundedEnergyOnBall (l : Filter ι) (D : ι → LocalConfiguration r s V) (z : RealFourSpace) (R : ℝ) (e' : Frame) (κ E : ℝ) :
    Prop where
  radius_pos : 0 < R
  frame_isSmoothOn : e'.IsSmoothOn (ball z R)
  tendsto_frame : TendstoSmoothLocally l (ball z R) (fun n => (D n).frame) e'
  eventually_isSmooth_and_bounded : ∀ᶠ n in l, ((D n).restrict (ball z R)).IsSmooth ∧ (∀ y ∈ ball z R, ‖selfDualFieldStrength (D n).frame (D n).potential y‖ ≤ κ) ∧
    IntegrableOn (D n).fieldStrengthNormSq (ball z R) ∧ (∫ y in ball z R, (D n).fieldStrengthNormSq y) ≤ E

def AssociatedSectionConverges : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι)
  (D : ι → LocalConfiguration r s V) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (D' : LocalConfiguration r s V) (W : Type) [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (act : GaugeAmbientAlgebra r s → W →L[ℝ] W)
  (ψ : ι → RealFourSpace → W), ConvergesAfterGauge P l D g D' → ContDiff ℝ ∞ act → act 1 = 1 →
  (∀ a ∈ unitary (GaugeAmbientAlgebra r s), (∀ w, ‖act a w‖ = ‖w‖) ∧ ∀ b, act (a * b) = act a * act b ∧
    act (b * a) = act b * act a) →
  (∀ x ∈ D'.domain, ∃ ρ > 0, ∀ k, ∃ C : ℝ, ∀ᶠ n in (l : Filter ι), ContDiffOn ℝ ∞ (ψ n) (ball x ρ) ∧
    ∀ I : List (Fin 4), I.length ≤ k → ∀ y ∈ ball x ρ,
      ‖iteratedCovariantDerivAlong (D n).frame (fun y i => fderiv ℝ act 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ((D n).potential y i))) I (ψ n) y‖ ≤ C) →
  ∃ ψ', TendstoSmoothLocally (l : Filter ι) D'.domain (fun n x => act (g n x) (ψ n x)) ψ' ∧
    (∀ x ∈ D'.domain, ∀ I : List (Fin 4), Tendsto (fun n =>
      ‖iteratedCovariantDerivAlong (D n).frame (fun y i => fderiv ℝ act 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ((D n).potential y i))) I (ψ n) x‖) l
      (𝓝 ‖iteratedCovariantDerivAlong D'.frame (fun y i => fderiv ℝ act 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra (D'.potential y i))) I ψ' x‖)) ∧
    ∀ O z, IsOpen O → D'.domain = O \ {z} → D'.frame.IsSmoothOn O → ContDiffOn ℝ ∞ D'.potential O →
      (∃ ρ > 0, ∀ I : List (Fin 4), ∃ C : ℝ, ∀ y ∈ ball z ρ \ {z}, ∀ᶠ n in (l : Filter ι),
        ‖iteratedCovariantDerivAlong (D n).frame (fun y i => fderiv ℝ act 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ((D n).potential y i))) I (ψ n) y‖ ≤ C) →
      ∃ ψ'', ContDiffOn ℝ ∞ ψ'' O ∧ EqOn ψ'' ψ' D'.domain

def LimitMeasureSingleAtom : Prop := ∀ (ι : Type) (l : Ultrafilter ι) (u : ι → RealFourSpace → ℝ) (v : RealFourSpace → ℝ) (z : RealFourSpace)
  (R : ℝ), 0 < R → ContinuousOn v (ball z R) →
  (∀ K ⊆ ball z R \ {z}, IsCompact K → TendstoUniformlyOn u v l K) →
  (∀ ρ < R, ∃ E, ∀ᶠ n in (l : Filter ι), ContinuousOn (u n) (closedBall z ρ) ∧
    (∫ y in ball z ρ, |u n y|) ≤ E) →
  ∃ m : ℝ, (∀ ρ ∈ Ioo 0 R, Tendsto (fun n => ∫ y in ball z ρ, u n y) l
      (𝓝 ((∫ y in ball z ρ, v y) + m))) ∧
    ∀ φ : RealFourSpace → ℝ, ContinuousOn φ (ball z R) → ∀ K ⊆ ball z R, IsCompact K →
      (∀ y ∈ ball z R \ K, φ y = 0) → Tendsto (fun n => ∫ y in ball z R, φ y * u n y) l
        (𝓝 ((∫ y in ball z R, φ y * v y) + m * φ z))

def EnergyLossQuantizedInBall : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι)
  (D : ι → LocalConfiguration r s V) (g : ι → RealFourSpace → GaugeAmbientAlgebra r s) (z : RealFourSpace) (R : ℝ) (e' : Frame) (κ E : ℝ) (A' : GaugePotential r s)
  (Φ' : RealFourSpace → V), BoundedEnergyOnBall l D z R e' κ E → ContDiffOn ℝ ∞ A' (ball z R) →
  ConvergesAfterGauge P l D g ⟨ball z R \ {z}, e', A', Φ'⟩ →
  ∃ m : GaugeFactor r s → ℕ, (∀ f, f.isRight → m f = 0) ∧
    ((∀ f, m f = 0) → ∀ ε > 0, ∃ ρ ∈ Ioo 0 R, ∀ᶠ n in (l : Filter ι),
      (∫ y in ball z ρ, (D n).fieldStrengthNormSq y) ≤ ε) ∧
    ∀ φ : RealFourSpace → ℝ, ContinuousOn φ (ball z R) → ∀ K ⊆ ball z R, IsCompact K →
      (∀ y ∈ ball z R \ K, φ y = 0) → ∀ f,
      Tendsto (fun n => ∫ y in ball z R, φ y * (factorNormSq f (selfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y))
          l (𝓝 (∫ y in ball z R, φ y * (factorNormSq f (selfDualFieldStrength e' A' y) * e'.volumeDensity y))) ∧
        Tendsto (fun n => ∫ y in ball z R, φ y * (factorNormSq f (antiSelfDualFieldStrength (D n).frame (D n).potential y) * (D n).frame.volumeDensity y)) l
          (𝓝 ((∫ y in ball z R, φ y * (factorNormSq f (antiSelfDualFieldStrength e' A' y) * e'.volumeDensity y)) +
            8 * Real.pi ^ 2 * m f * φ z))

end MonopoleEquations
