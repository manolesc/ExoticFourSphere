import MonopoleEquations.ConnectionsAndCurvature.FramesAndConnections
open scoped ContDiff Topology
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

def frameSumSecondDeriv (e : Frame) (u : RealFourSpace → ℝ) (x : RealFourSpace) : ℝ := ∑ i, e.directionalDeriv i (e.directionalDeriv i u) x

def frameGradientSq (e : Frame) (u : RealFourSpace → ℝ) (x : RealFourSpace) : ℝ := ∑ i, (e.directionalDeriv i u x) ^ 2

def FrameBoundedOn (e : Frame) (S : Set RealFourSpace) (k : ℕ) (K : ℝ) : Prop :=
  ∀ x ∈ S, ‖e.coframe x‖ ≤ K ∧ ∀ j ≤ k, ‖iteratedFDeriv ℝ j e x‖ ≤ K

def MeanValueInequality : Prop := ∀ K : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ (e : Frame) (u : RealFourSpace → ℝ) (x : RealFourSpace) (ρ S B : ℝ),
  0 < ρ → ρ ≤ 1 → 0 ≤ B → e.IsSmoothOn (ball x ρ) → FrameBoundedOn e (ball x ρ) 2 K →
  ContDiffOn ℝ ∞ u (ball x ρ) → (∀ y ∈ ball x ρ, 0 ≤ u y ∧ u y ≤ S ∧ -B ≤ frameSumSecondDeriv e u y) →
  u x ≤ C * ((∫ y in ball x ρ, u y) / ρ ^ 4 + B * ρ ^ 2 + ρ * S)

def SubsolutionEpsilonRegularity : Prop := ∀ K a : ℝ, ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
  ∀ (e : Frame) (u : RealFourSpace → ℝ) (x : RealFourSpace) (r A : ℝ),
  0 < r → r ≤ 1 → 0 ≤ A → e.IsSmoothOn (ball x r) → FrameBoundedOn e (ball x r) 2 K →
  ContDiffOn ℝ ∞ u (ball x r) → IntegrableOn u (ball x r) →
  (∀ y ∈ ball x r, 0 ≤ u y ∧ -(A + a * (u y * √(u y))) ≤ frameSumSecondDeriv e u y) →
  (∫ y in ball x r, u y) ≤ ε →
  u x ≤ C * (A * r ^ 2 + (∫ y in ball x r, u y) / r ^ 4)

def FrameSumSecondDerivRules : Prop := ∀ (e : Frame) (U : Set RealFourSpace), e.IsSmoothOn U →
  (∀ (u : RealFourSpace → ℝ), ContDiffOn ℝ ∞ u U → ∀ x ∈ U, IsLocalMax u x →
    frameSumSecondDeriv e u x ≤ 0 ∧ ∀ i, e.directionalDeriv i u x = 0) ∧
  (∀ (u v : RealFourSpace → ℝ), ContDiffOn ℝ ∞ u U → ContDiffOn ℝ ∞ v U → ∀ x ∈ U,
    frameSumSecondDeriv e (fun y => u y * v y) x =
      u x * frameSumSecondDeriv e v x + v x * frameSumSecondDeriv e u x + 2 * ∑ i, e.directionalDeriv i u x * e.directionalDeriv i v x ∧
    frameSumSecondDeriv e (fun y => u y + v y) x = frameSumSecondDeriv e u x + frameSumSecondDeriv e v x) ∧
  (∀ (u : RealFourSpace → ℝ) (φ : ℝ → ℝ) (I : Set ℝ), IsOpen I → ContDiffOn ℝ ∞ φ I → ContDiffOn ℝ ∞ u U →
    MapsTo u U I → ∀ x ∈ U, frameSumSecondDeriv e (fun y => φ (u y)) x =
      deriv φ (u x) * frameSumSecondDeriv e u x + deriv (deriv φ) (u x) * frameGradientSq e u x ∧
      ∀ i, e.directionalDeriv i (fun y => φ (u y)) x = deriv φ (u x) * e.directionalDeriv i u x) ∧
  (∀ (u : RealFourSpace → ℝ), ContDiffOn ℝ ∞ u U → ∀ x ∈ U, frameSumSecondDeriv e u x =
    ∑ i, (fderiv ℝ (fderiv ℝ u) x (e.basisVector i x) (e.basisVector i x) +
      fderiv ℝ u x (fderiv ℝ (e.basisVector i) x (e.basisVector i x))))

def QuadraticSubsolutionInteriorBound : Prop := ∀ K c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
  ∀ (e : Frame) (G : RealFourSpace → ℝ) (x : RealFourSpace) (r B : ℝ), 0 < r → r ≤ 1 → 0 ≤ B →
  e.IsSmoothOn (ball x r) → FrameBoundedOn e (ball x r) 1 K → ContDiffOn ℝ ∞ G (ball x r) →
  (∀ y ∈ ball x r, 0 ≤ G y ∧ c * G y ^ 2 - B ≤ frameSumSecondDeriv e G y) → G x ≤ C * (1 / r ^ 2 + √B)

def GradientInteriorEstimate : Prop := ∀ K M B : ℝ, ∃ C : ℝ, 0 < C ∧
  ∀ (e : Frame) (f g h : RealFourSpace → ℝ) (x : RealFourSpace) (r : ℝ), 0 < r → r ≤ 1 →
  e.IsSmoothOn (ball x r) → FrameBoundedOn e (ball x r) 1 K →
  ContDiffOn ℝ ∞ f (ball x r) → ContDiffOn ℝ ∞ g (ball x r) →
  (∀ y ∈ ball x r, 0 ≤ f y ∧ f y ≤ M ∧ 0 ≤ g y ∧ 0 ≤ h y ∧ g y - B ≤ frameSumSecondDeriv e f y ∧
    h y - B * (1 + g y * √(g y)) ≤ frameSumSecondDeriv e g y ∧
    frameGradientSq e f y ≤ 4 * f y * g y ∧ frameGradientSq e g y ≤ 4 * g y * h y) →
  g x ≤ C / r ^ 2

def SubsolutionBoundedNearPuncture : Prop := ∀ (e : Frame) (u : RealFourSpace → ℝ) (R K δ : ℝ), 0 < R → 0 < δ → δ ≤ 1 →
  e.IsSmoothOn (ball 0 R) → ContDiffOn ℝ ∞ u (ball 0 R \ {0}) →
  (∀ y ∈ ball (0 : RealFourSpace) R \ {0}, 0 ≤ u y ∧ u y ≤ K * ‖y‖ ^ (δ - 2) ∧
    -(K * ‖y‖ ^ (δ - 2) * u y) ≤ frameSumSecondDeriv e u y) →
  ∃ ρ M : ℝ, 0 < ρ ∧ ∀ y ∈ ball (0 : RealFourSpace) ρ \ {0}, u y ≤ M

def RemovablePointSingularitySqNorm : Prop := ∀ (e : Frame) (f h : RealFourSpace → ℝ) (R K δ : ℝ), 0 < R → 0 < δ → δ ≤ 1 →
  e.IsSmoothOn (ball 0 R) → ContDiffOn ℝ ∞ f (ball 0 R \ {0}) →
  (∀ y ∈ ball (0 : RealFourSpace) R \ {0}, 0 ≤ f y ∧ 0 ≤ h y ∧ f y ≤ K * ‖y‖ ^ (2 * δ - 4) ∧
    frameGradientSq e f y ≤ 4 * f y * h y ∧
    (2 - δ / 2) * h y - K * ‖y‖ ^ (δ - 2) * (1 + f y) ≤ frameSumSecondDeriv e f y) →
  ∃ ρ M : ℝ, 0 < ρ ∧ ∀ y ∈ ball (0 : RealFourSpace) ρ \ {0}, f y ≤ M

def MonotoneHoleFillingDecay : Prop := ∀ C θ : ℝ, 0 < θ → θ < 1 → ∃ δ C' : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < C' ∧
  ∀ (I : ℝ → ℝ) (R B : ℝ), 0 < R → 0 ≤ B → (∀ r ∈ Ioc 0 R, 0 ≤ I r) → MonotoneOn I (Ioc 0 R) →
  (∀ r ∈ Ioc 0 R, I (θ * r) ≤ C * (I r - I (θ * r)) + B * r ^ 2) →
  ∀ r ∈ Ioc 0 R, I r ≤ C' * (I R + B * R ^ 2) * (r / R) ^ (2 * δ)

section
variable {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

def UniformContDiffBound (l : Filter ι) (V : ι → Set E) (k : ℕ) (f : ι → E → W) : Prop :=
  ∃ C : ℝ, ∀ᶠ n in l, IsOpen (V n) ∧ ContDiffOn ℝ ∞ (f n) (V n) ∧
    ∀ j ≤ k, ∀ y ∈ V n, ‖iteratedFDeriv ℝ j (f n) y‖ ≤ C

def LocallyUniformContDiffBounded (l : Filter ι) (U : Set E) (f : ι → E → W) : Prop :=
  ∀ x ∈ U, ∀ k, ∃ ρ > 0, UniformContDiffBound l (fun _ => ball x ρ) k f

structure TendstoSmoothLocally (l : Filter ι) (U : Set E) (f : ι → E → W) (g : E → W) : Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ ∞ g U
  tendsto_iteratedFDeriv : ∀ x ∈ U, ∀ k, ∃ ρ > 0, ∀ ε > 0, ∀ᶠ n in l, ContDiffOn ℝ ∞ (f n) (ball x ρ) ∧
    ∀ j ≤ k, ∀ y ∈ ball x ρ, ‖iteratedFDeriv ℝ j (f n) y - iteratedFDeriv ℝ j g y‖ ≤ ε
end

def SmoothLocalCompactness : Prop := ∀ (ι E W : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (l : Ultrafilter ι) (U : Set E) (f : ι → E → W), IsOpen U → LocallyUniformContDiffBounded (l : Filter ι) U f →
  ∃ g, TendstoSmoothLocally (l : Filter ι) U f g

def negRay (q : RealFourSpace) : Set RealFourSpace := {y | ∃ s : ℝ, 0 ≤ s ∧ y = -(s • q)}

def SmoothExtensionAcrossRay : Prop := ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] (U : Set RealFourSpace) (q : RealFourSpace) (f : RealFourSpace → W), IsOpen U →
  ContDiffOn ℝ ∞ f (U \ negRay q) →
  (∀ x ∈ U, ∃ ρ > 0, ∀ k, ∃ C, ∀ y ∈ ball x ρ \ negRay q, ‖iteratedFDeriv ℝ k f y‖ ≤ C) →
  ∃ g : RealFourSpace → W, ContDiffOn ℝ ∞ g U ∧ EqOn g f (U \ negRay q)

end MonopoleEquations
