import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace LocalConfiguration
variable (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (D : LocalConfiguration r s V)
def rescale (x₀ : RealFourSpace) (ρ : ℝ) : LocalConfiguration r s V :=
  ⟨(fun y => x₀ + ρ • y) ⁻¹' D.domain, fun y => D.frame (x₀ + ρ • y), fun y => ρ • D.potential (x₀ + ρ • y),
    fun y => ρ • D.spinor (x₀ + ρ • y)⟩
def applyGaugeTransform (g : RealFourSpace → GaugeAmbientAlgebra r s) : LocalConfiguration r s V := ⟨D.domain, D.frame, gaugeTransform D.frame g D.potential, fun x => P.groupAction (g x) (D.spinor x)⟩
def restrict (S : Set RealFourSpace) : LocalConfiguration r s V := ⟨S, D.frame, D.potential, D.spinor⟩
def energy (S : Set RealFourSpace) : ℝ := ∫ y in S, D.jetNormSq P 0 y
def BackgroundJetBoundOn (d : ℕ) (S : Set RealFourSpace) (κ : ℝ) : Prop := ∀ y ∈ S, D.BackgroundJetBound P τ d y κ ∧ ‖D.spinor y‖ ≤ κ
end LocalConfiguration

def ForallRepresentation (X : ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V],
    QuaternionicRepresentation r s V → (GaugeFactor r s → ℝ) → Prop) : Prop :=
  ∀ (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ), P.IsQuaternionicUnitary → X r s V P τ

def RescalingProperties : Prop := ForallRepresentation fun r s V _ _ P τ => ∀ (D : LocalConfiguration r s V) (x₀ : RealFourSpace) (ρ : ℝ), 0 < ρ →
  (D.IsSmooth → (D.rescale x₀ ρ).IsSmooth) ∧
  (∀ d y t, (D.rescale x₀ ρ).BackgroundJetBound P τ d y (ρ * t) ↔ D.BackgroundJetBound P τ d (x₀ + ρ • y) t) ∧
  (∀ d y t, (D.rescale x₀ ρ).FieldJetBound P d y (ρ * t) ↔ D.FieldJetBound P d (x₀ + ρ • y) t) ∧
  (∀ k y, (D.rescale x₀ ρ).jetNormSq P k y = ρ ^ (2 * k + 4) * D.jetNormSq P k (x₀ + ρ • y)) ∧
  (∀ i j y, (D.rescale x₀ ρ).fieldStrengthComponent i j y = ρ ^ 2 • D.fieldStrengthComponent i j (x₀ + ρ • y)) ∧
  (∀ a y, (D.rescale x₀ ρ).curvatureResidual P τ a y = ρ ^ 2 • D.curvatureResidual P τ a (x₀ + ρ • y)) ∧
  (∀ y, P.chiralOperator (D.rescale x₀ ρ).frame (D.rescale x₀ ρ).potential (D.rescale x₀ ρ).spinor y =
    ρ ^ 2 • P.chiralOperator D.frame D.potential D.spinor (x₀ + ρ • y)) ∧
  (∀ y, (D.rescale x₀ ρ).chiralSecondOrderResidual P y = ρ ^ 3 • D.chiralSecondOrderResidual P (x₀ + ρ • y)) ∧
  (∀ S k K, ρ ≤ 1 → FrameBoundedOn D.frame S k K →
    FrameBoundedOn (D.rescale x₀ ρ).frame ((fun y => x₀ + ρ • y) ⁻¹' S) k K) ∧
  (∀ (S : Set RealFourSpace) (u : RealFourSpace → ℝ), (∫ y in (fun y => x₀ + ρ • y) ⁻¹' S, ρ ^ 4 * u (x₀ + ρ • y)) =
      ∫ y in S, u y) ∧
  (∀ (S : Set RealFourSpace) (u : RealFourSpace → ℝ), IntegrableOn (fun y => ρ ^ 4 * u (x₀ + ρ • y))
      ((fun y => x₀ + ρ • y) ⁻¹' S) ↔ IntegrableOn u S)

def GaugeInvarianceProperties : Prop := ForallRepresentation fun r s V _ _ P τ => ∀ (D : LocalConfiguration r s V) (g : RealFourSpace → GaugeAmbientAlgebra r s), D.IsSmooth →
  IsSmoothUnitaryOn g D.domain → (D.applyGaugeTransform P g).IsSmooth ∧ ∀ x ∈ D.domain,
  (∀ d t, (D.applyGaugeTransform P g).BackgroundJetBound P τ d x t ↔ D.BackgroundJetBound P τ d x t) ∧
  (∀ d t, (D.applyGaugeTransform P g).FieldJetBound P d x t ↔ D.FieldJetBound P d x t) ∧
  (∀ k, (D.applyGaugeTransform P g).jetNormSq P k x = D.jetNormSq P k x) ∧ ‖(D.applyGaugeTransform P g).spinor x‖ = ‖D.spinor x‖ ∧
  (∀ a, (D.applyGaugeTransform P g).curvatureResidual P τ a x = InfinitesimalGaugeAlgebra.adjointAction (g x) (D.curvatureResidual P τ a x)) ∧
  P.chiralOperator D.frame (D.applyGaugeTransform P g).potential (D.applyGaugeTransform P g).spinor x = P.groupAction (g x) (P.chiralOperator D.frame D.potential D.spinor x) ∧
  (D.applyGaugeTransform P g).chiralSecondOrderResidual P x = P.groupAction (g x) (D.chiralSecondOrderResidual P x)

def FieldEpsilonRegularity : Prop := ForallRepresentation fun r s V _ _ P τ => ∀ K : ℝ, ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
  ∀ (D : LocalConfiguration r s V) (x : RealFourSpace) (ρ κ : ℝ), D.IsSmooth → 0 < ρ → ρ ≤ 1 → ball x ρ ⊆ D.domain →
  FrameBoundedOn D.frame (ball x ρ) 2 K → D.BackgroundJetBoundOn P τ 3 (ball x ρ) κ → IntegrableOn (D.jetNormSq P 0) (ball x ρ) →
  D.energy P (ball x ρ) ≤ ε → D.jetNormSq P 0 x ≤ C * (κ ^ 6 * ρ ^ 2 + D.energy P (ball x ρ) / ρ ^ 4)

def HigherInteriorEstimates : Prop := ForallRepresentation fun r s V _ _ P τ => ∀ (K : ℝ) (k : ℕ), ∃ C : ℝ, 0 < C ∧
  ∀ (D : LocalConfiguration r s V) (x : RealFourSpace) (ρ t : ℝ), D.IsSmooth → 0 < ρ → ρ ≤ 1 → ball x ρ ⊆ D.domain →
  FrameBoundedOn D.frame (ball x ρ) 1 K → D.BackgroundJetBoundOn P τ (k + 3) (ball x ρ) t →
  (∀ y ∈ ball x ρ, D.jetNormSq P 0 y ≤ t ^ 4) → D.jetNormSq P k x ≤ C * t ^ 4 * (t + 1 / ρ) ^ (2 * k)

def IntegralCutoffFrameSecondDerivBound : Prop := ∀ K : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ (e : Frame) (U : Set RealFourSpace) (w χ : RealFourSpace → ℝ) (M : ℝ),
  e.IsSmoothOn U → FrameBoundedOn e U 2 K → ContDiffOn ℝ ∞ w U → ContDiff ℝ ∞ χ → HasCompactSupport χ →
  tsupport χ ⊆ U → (∀ y ∈ U, |w y| ≤ M) →
  |∫ y, χ y * frameSumSecondDeriv e w y| ≤
    C * M * ∫ y, (|χ y| + ‖fderiv ℝ χ y‖ + ‖fderiv ℝ (fderiv ℝ χ) y‖)

def SpinorAnnulusEnergyBound : Prop := ForallRepresentation fun r s V _ _ P τ => ∀ K κ : ℝ, ∃ C : ℝ, 0 < C ∧
  ∀ (D : LocalConfiguration r s V) (z : RealFourSpace) (a b : ℝ), D.IsSmooth → 0 < a → 4 * a ≤ b → 2 * b ≤ 1 →
  annulus z (a / 2) (2 * b) ⊆ D.domain → FrameBoundedOn D.frame (annulus z (a / 2) (2 * b)) 2 K →
  D.BackgroundJetBoundOn P τ 3 (annulus z (a / 2) (2 * b)) κ → IntegrableOn (D.jetNormSq P 0) (annulus z (a / 2) (2 * b)) →
  D.energy P (annulus z (a / 2) (2 * b)) ≤ 1 →
  (∫ y in annulus z a b, iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) 1 D.spinor y) ≤ C * b

def AnnulusJetEnergyBoundByEnds : Prop := ForallRepresentation fun r s V _ _ P τ => ∀ K κ : ℝ, ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
  ∀ (D : LocalConfiguration r s V) (z : RealFourSpace) (a b : ℝ), D.IsSmooth → 0 < a → a ≤ b → 16 * b ≤ 1 →
  annulus z (a / 16) (16 * b) ⊆ D.domain → D.frame.IsSmoothOn (ball z (16 * b)) →
  FrameBoundedOn D.frame (ball z (16 * b)) 2 K → D.BackgroundJetBoundOn P τ 3 (annulus z (a / 16) (16 * b)) κ →
  IntegrableOn (D.jetNormSq P 0) (annulus z (a / 16) (16 * b)) → D.energy P (annulus z (a / 16) (16 * b)) ≤ ε →
  D.energy P (annulus z a b) ≤ C * (D.energy P (annulus z (a / 16) a) + D.energy P (annulus z b (16 * b))) + C * b

def NeckJetPowerDecay : Prop := ForallRepresentation fun r s V _ _ P τ => ∀ K κ : ℝ, ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ δ ≤ 1 ∧
  ∀ k : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ (D : LocalConfiguration r s V) (z : RealFourSpace) (a b : ℝ), D.IsSmooth → 0 < a → b ≤ 1 →
  annulus z a b ⊆ D.domain → D.frame.IsSmoothOn (ball z b) → FrameBoundedOn D.frame (ball z b) 2 K →
  D.BackgroundJetBoundOn P τ (k + 3) (annulus z a b) κ → IntegrableOn (D.jetNormSq P 0) (annulus z a b) →
  D.energy P (annulus z a b) ≤ ε → ∀ y, 2 * a ≤ ‖y - z‖ → ‖y - z‖ ≤ b / 2 →
  D.jetNormSq P k y ≤ C * ((a / ‖y - z‖) ^ δ + (‖y - z‖ / b) ^ δ) / ‖y - z‖ ^ (2 * k + 4)

structure LocalConfiguration.OnPuncturedBall (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (D : LocalConfiguration r s V) (R : ℝ) : Prop where
  radius_pos : 0 < R
  isSmooth : D.IsSmooth
  domain_eq : D.domain = ball 0 R \ {0}
  frame_isSmoothOn : D.frame.IsSmoothOn (ball 0 R)
  exists_backgroundJetBoundOn : ∀ d, ∃ κ, D.BackgroundJetBoundOn P τ d (ball 0 R \ {0}) κ
  integrableOn_jetNormSq : IntegrableOn (D.jetNormSq P 0) (ball 0 R \ {0})

def PuncturedJetBounded : Prop := ForallRepresentation fun r s V _ _ P τ => ∀ (D : LocalConfiguration r s V) (R : ℝ), D.OnPuncturedBall P τ R →
  ∀ k, ∃ M, ∀ y ∈ ball (0 : RealFourSpace) (R / 2) \ {0}, D.jetNormSq P k y ≤ M

def RemovablePointSingularity : Prop := ForallRepresentation fun r s V _ _ P τ => ∀ (D : LocalConfiguration r s V) (R : ℝ), D.OnPuncturedBall P τ R →
  ∃ (g : RealFourSpace → GaugeAmbientAlgebra r s) (A : GaugePotential r s) (Φ : RealFourSpace → V), IsSmoothUnitaryOn g (ball 0 (R / 4) \ {0}) ∧
    ContDiffOn ℝ ∞ A (ball 0 (R / 4)) ∧ ContDiffOn ℝ ∞ Φ (ball 0 (R / 4)) ∧
    EqOn A (D.applyGaugeTransform P g).potential (ball 0 (R / 4) \ {0}) ∧ EqOn Φ (D.applyGaugeTransform P g).spinor (ball 0 (R / 4) \ {0})

def StarShapedRadialGauge : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Filter ι) (D : ι → LocalConfiguration r s V)
  (q : ι → RealFourSpace) (R : ℝ), UniformlyBoundedFrames l (fun n => (D n).domain) (fun n => (D n).frame) →
  (∀ᶠ n in l, (D n).IsSmooth ∧ StarConvex ℝ (q n) (D n).domain ∧ (D n).domain ⊆ ball (q n) R) →
  (∀ d, ∃ t, ∀ᶠ n in l, ∀ x ∈ (D n).domain, (D n).FieldJetBound P d x t) →
  ∃ g : ι → RealFourSpace → GaugeAmbientAlgebra r s, (∀ᶠ n in l, IsSmoothUnitaryOn (g n) (D n).domain) ∧ ∀ k,
    UniformContDiffBound l (fun n => (D n).domain) k (fun n => ((D n).applyGaugeTransform P (g n)).potential) ∧
    UniformContDiffBound l (fun n => (D n).domain) k (fun n => ((D n).applyGaugeTransform P (g n)).spinor)

def EquationsPassToSmoothLimit : Prop := ForallRepresentation fun r s V _ _ P τ => ∀ (ι : Type) (l : Ultrafilter ι)
  (D : ι → LocalConfiguration r s V) (D' : LocalConfiguration r s V), D'.frame.IsSmoothOn D'.domain →
  TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => (D n).frame) D'.frame → TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => (D n).potential) D'.potential →
  TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => (D n).spinor) D'.spinor →
  (∀ i j, TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => (D n).fieldStrengthComponent i j) (D'.fieldStrengthComponent i j)) ∧
  (∀ a, TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => (D n).curvatureResidual P τ a) (D'.curvatureResidual P τ a)) ∧
  TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => P.chiralOperator (D n).frame (D n).potential (D n).spinor) (P.chiralOperator D'.frame D'.potential D'.spinor) ∧
  TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => (D n).chiralSecondOrderResidual P) (D'.chiralSecondOrderResidual P) ∧
  (∀ k, TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => (D n).jetNormSq P k) (D'.jetNormSq P k)) ∧
  TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => (D n).frame.volumeDensity) D'.frame.volumeDensity ∧
  TendstoSmoothLocally (l : Filter ι) D'.domain (fun n => (D n).frame.coframe) D'.frame.coframe ∧
  (∀ x ∈ D'.domain, ∀ d t, (∀ᶠ n in (l : Filter ι), (D n).BackgroundJetBound P τ d x t) → D'.BackgroundJetBound P τ d x t)

end MonopoleEquations
