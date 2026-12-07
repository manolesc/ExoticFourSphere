import MonopoleEquations.BubbleTreeModels.ThickenedRegion
import MonopoleEquations.BubblingCompactness.RemovableSingularityAndBubbling
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
variable {r s : ℕ}

def IsParallelTransportSolution (b : ℝ → InfinitesimalGaugeAlgebra r s) (T : ℝ → GaugeAmbientAlgebra r s) : Prop := T 0 = 1 ∧ ∀ σ ∈ Icc (0 : ℝ) 1,
  HasDerivWithinAt T (-(InfinitesimalGaugeAlgebra.toGaugeAlgebra (b σ)) * T σ) (Icc 0 1) σ
def parallelTransport (b : ℝ → InfinitesimalGaugeAlgebra r s) : GaugeAmbientAlgebra r s := Classical.epsilon (IsParallelTransportSolution b) 1
def contract {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (u : RealFourSpace) (a : CotangentTensor W) : W := ∑ m, u m • a m
theorem segmentParallelTransport_eq_parallelTransport (A : GaugePotential r s) (x y : RealFourSpace) :
    segmentParallelTransport A x y = parallelTransport fun σ => contract (y - x) (A (x + σ • (y - x))) := rfl

def OrderedExponentialProperties : Prop := ∀ (r s : ℕ) (b : ℝ → InfinitesimalGaugeAlgebra r s), ContinuousOn b (Icc 0 1) →
  (∃ T, IsParallelTransportSolution b T) ∧
  (∀ T, IsParallelTransportSolution b T → parallelTransport b = T 1 ∧ (∀ σ ∈ Icc (0 : ℝ) 1, T σ ∈ unitary (GaugeAmbientAlgebra r s)) ∧
    (∀ T', IsParallelTransportSolution b T' → EqOn T T' (Icc 0 1)) ∧
    ∀ φ φ' : ℝ → ℝ, MapsTo φ (Icc 0 1) (Icc 0 1) → ContinuousOn φ' (Icc 0 1) →
      (∀ σ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' σ) (Icc 0 1) σ) →
      parallelTransport (fun σ => φ' σ • b (φ σ)) = T (φ 1) * star (T (φ 0))) ∧
  (∀ b', EqOn b b' (Icc 0 1) → parallelTransport b = parallelTransport b') ∧
  (∀ b', ContinuousOn b' (Icc 0 1) → ‖parallelTransport b - parallelTransport b'‖ ≤ ∫ σ in (0 : ℝ)..1, ‖b σ - b' σ‖) ∧
  parallelTransport (0 : ℝ → InfinitesimalGaugeAlgebra r s) = 1 ∧
  ∀ g g' : ℝ → GaugeAmbientAlgebra r s, (∀ σ ∈ Icc (0 : ℝ) 1, g σ ∈ unitary (GaugeAmbientAlgebra r s) ∧ HasDerivWithinAt g (g' σ) (Icc 0 1) σ) →
    ContinuousOn g' (Icc 0 1) →
    parallelTransport (fun σ => InfinitesimalGaugeAlgebra.adjointAction (g σ) (b σ) - InfinitesimalGaugeAlgebra.ofGaugeAlgebra (g' σ * star (g σ))) = g 1 * parallelTransport b * star (g 0)
def ParallelTransportContDiff : Prop := ∀ r s : ℕ,
  (ContDiff ℝ ∞ fun β : C(unitInterval, InfinitesimalGaugeAlgebra r s) => parallelTransport fun σ => β (projIcc 0 1 zero_le_one σ)) ∧
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (U : Set E) (O : Set (ℝ × E))
    (b : ℝ × E → InfinitesimalGaugeAlgebra r s), IsOpen U → IsOpen O → Icc (0 : ℝ) 1 ×ˢ U ⊆ O → ContDiffOn ℝ ∞ b O →
    ContDiffOn ℝ ∞ (fun x => parallelTransport fun σ => b (σ, x)) U

def rayInChartAtInfinity (Y θ : RealFourSpace) (R τ : ℝ) : RealFourSpace := ofQuaternion (-(τ • (toQuaternion (τ • Y + R • θ))⁻¹))
def FramingAtInfinityProperties : Prop := ∀ (r s : ℕ) (v : TwoChartConnection r s), v.IsSmoothAntiSelfDual →
  (∀ Y θ, θ ≠ 0 → v.transportFromInfinity Y θ ∈ unitary (GaugeAmbientAlgebra r s) ∧
    Tendsto (fun R : ℝ => segmentParallelTransport v.potential (Y + R • θ) Y * v.clutchingMap (Y + R • θ)) atTop (𝓝 (v.transportFromInfinity Y θ)) ∧
    (∀ c : ℝ, 0 < c → v.transportFromInfinity Y (c • θ) = v.transportFromInfinity Y θ) ∧
    (∀ ρ : ℝ, v.transportFromInfinity Y θ = segmentParallelTransport v.potential (Y + ρ • θ) Y * v.transportFromInfinity (Y + ρ • θ) θ) ∧
    ∀ R : ℝ, ‖Y‖ < R * ‖θ‖ → v.transportFromInfinity Y θ = segmentParallelTransport v.potential (Y + R • θ) Y * v.clutchingMap (Y + R • θ) *
      parallelTransport fun τ => contract (deriv (rayInChartAtInfinity Y θ R) τ) (v.potentialAtInfinity (rayInChartAtInfinity Y θ R τ))) ∧
  ContDiffOn ℝ ∞ (fun w : RealFourSpace × RealFourSpace => v.transportFromInfinity w.1 w.2) (univ ×ˢ {0}ᶜ) ∧
  (∀ y, y ≠ 0 → v.transportFromInfinity y y = v.clutchingMap y * segmentParallelTransport v.potentialAtInfinity 0 (quaternionNegInv y)) ∧
  ∀ v' h0 h1, v.BasedIsomorphism v' h0 h1 → v'.IsSmoothAntiSelfDual → ∀ Y θ, θ ≠ 0 → v'.transportFromInfinity Y θ = h0 Y * v.transportFromInfinity Y θ

def EnergyDensityProperties : Prop := ForallRepresentation fun r s _ _ _ P _ => ∀ v : TwoChartConnection r s, v.IsSmoothAntiSelfDual →
  (∃ C, ∀ y, v.energyDensity y ≤ C * (1 + ‖y‖ ^ 2)⁻¹ ^ 4) ∧ ContDiff ℝ ∞ v.energyDensity ∧ (∀ y, 0 ≤ v.energyDensity y) ∧
  (∀ y, ‖fieldStrength Frame.flat v.potential y‖ ^ 2 = v.energyDensity y) ∧ (∀ w, selfDualFieldStrength Frame.flat v.potentialAtInfinity w = 0) ∧
  (∀ y, y ≠ 0 → v.energyDensity y = antiSelfDualEnergyDensity Frame.flat v.potentialAtInfinity (quaternionNegInv y) / ‖y‖ ^ 8) ∧
  Integrable v.energyDensity ∧ Integrable (fun y => v.energyDensity y • y) ∧ Integrable (fun y => v.energyDensity y * ‖y‖ ^ 2) ∧
  (v.energy = 0 ↔ ∀ y, fieldStrength Frame.flat v.potential y = 0) ∧ (v.energy = 0 → ∀ w, fieldStrength Frame.flat v.potentialAtInfinity w = 0) ∧
  (∀ h0 h1, IsSmoothUnitaryOn h0 univ → IsSmoothUnitaryOn h1 univ →
    (TwoChartConnection.mk (fun y => h0 y * v.clutchingMap y * star (h1 (quaternionNegInv y))) (gaugeTransform Frame.flat h0 v.potential)
      (gaugeTransform Frame.flat h1 v.potentialAtInfinity)).IsSmoothAntiSelfDual) ∧
  ∀ v' h0 h1, v.BasedIsomorphism v' h0 h1 → v'.energyDensity = v.energyDensity ∧ v'.codiffSelfDualKernelDim = v.codiffSelfDualKernelDim ∧
    ∀ ψ, ψ ∈ v.chiralAdjointL2Kernel P ↔ (fun y => P.groupAction (h0 y) (ψ y)) ∈ v'.chiralAdjointL2Kernel P

def DecayingSubharmonicSectionVanishes : Prop := ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  (Γ : Connection W) (u : RealFourSpace → W), Γ.IsMetricOn {0}ᶜ → ContDiffOn ℝ ∞ u {0}ᶜ →
  (∀ y, y ≠ 0 → 0 ≤ ⟪divCovariantDeriv Frame.flat Γ u y, u y⟫) → (∃ C, ∀ y, y ≠ 0 → ‖y‖ < 1 → ‖u y‖ ≤ C) →
  Tendsto u (cocompact RealFourSpace) (𝓝 0) → ∀ y, y ≠ 0 → u y = 0

def RadialGaugeExistsUnique : Prop := ∀ (r s : ℕ) (A : GaugePotential r s), ContDiff ℝ ∞ A →
  IsSmoothUnitaryOn (fun w => segmentParallelTransport A w 0) univ ∧ (∀ w, contract w (gaugeTransform Frame.flat (fun w => segmentParallelTransport A w 0) A w) = 0) ∧
  (∀ A' : GaugePotential r s, ContDiff ℝ ∞ A' → (∀ w, contract w (A w) = 0) → (∀ w, contract w (A' w) = 0) →
    (∀ w, fieldStrength Frame.flat A w = fieldStrength Frame.flat A' w) → A = A') ∧
  ((∀ w, fieldStrength Frame.flat A w = 0) → gaugeTransform Frame.flat (fun w => segmentParallelTransport A w 0) A = 0)

def quaternionAffineMap (c : RealFourSpace) (q : ℍ) (y : RealFourSpace) : RealFourSpace := c + leftRightMulCLM q 1 y
def pullbackSimilarity (A : GaugePotential r s) (c : RealFourSpace) (q : ℍ) : GaugePotential r s := pullbackPotential A (quaternionAffineMap c q) fun _ => leftRightMulCLM q 1
def SimilarityPullbackLaws : Prop := ∀ (r s : ℕ) (A : GaugePotential r s) (c : RealFourSpace) (q : ℍ),
  (∀ x y, segmentParallelTransport (pullbackSimilarity A c q) x y = segmentParallelTransport A (quaternionAffineMap c q x) (quaternionAffineMap c q y)) ∧
  (∀ (t : ℝ) (p : ℍ), leftRightMulCLM (t • p) 1 = t • leftRightMulCLM p 1) ∧ (∀ y, ‖leftRightMulCLM q 1 y‖ = ‖q‖ * ‖y‖) ∧
  (∀ U, IsOpen U → ContDiffOn ℝ ∞ A U → ContDiffOn ℝ ∞ (pullbackSimilarity A c q) (quaternionAffineMap c q ⁻¹' U) ∧
    (∀ y, quaternionAffineMap c q y ∈ U → antiSelfDualFieldStrength Frame.flat (pullbackSimilarity A c q) y = ‖q‖ ^ 2 • antiSelfDualFieldStrength Frame.flat A (quaternionAffineMap c q y) ∧
      selfDualFieldStrength Frame.flat (pullbackSimilarity A c q) y = selfDualTensorMap (star q) 1 (selfDualFieldStrength Frame.flat A (quaternionAffineMap c q y))) ∧
    ∀ g, ContDiffOn ℝ ∞ g U → ∀ y, quaternionAffineMap c q y ∈ U →
      pullbackSimilarity (gaugeTransform Frame.flat g A) c q y = gaugeTransform Frame.flat (g ∘ quaternionAffineMap c q) (pullbackSimilarity A c q) y) ∧
  ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (f : RealFourSpace → W), q ≠ 0 →
    (Integrable (f ∘ quaternionAffineMap c q) ↔ Integrable f) ∧ ‖q‖ ^ 4 • ∫ y, f (quaternionAffineMap c q y) = ∫ y, f y
def ExistsSimilarityPullbackConnection : Prop := ∀ (r s : ℕ) (v : TwoChartConnection r s), v.IsSmoothAntiSelfDual → ∀ (c : RealFourSpace) (q : ℍ), q ≠ 0 →
  ∃ v' : TwoChartConnection r s, v'.IsSmoothAntiSelfDual ∧ v'.potential = pullbackSimilarity v.potential c q ∧
    ∀ Y θ, θ ≠ 0 → v'.transportFromInfinity Y θ = v.transportFromInfinity (quaternionAffineMap c q Y) (leftRightMulCLM q 1 θ)

def RotationInvariantAntiSelfDualIsFlat : Prop := ∀ (r s : ℕ) (A : GaugePotential r s) (I : ℍ), I ≠ 0 → I.re = 0 → ContDiffOn ℝ ∞ A {0}ᶜ →
  (∀ y, y ≠ 0 → selfDualFieldStrength Frame.flat A y = 0) → (∃ C, ∀ y, y ≠ 0 → ‖antiSelfDualFieldStrength Frame.flat A y‖ ≤ C) →
  (∃ C, ∀ y, 1 ≤ ‖y‖ → ‖A y‖ ≤ C / ‖y‖ ^ 2) →
  (∀ (σ : ℝ) y, y ≠ 0 → pullbackSimilarity A 0 (NormedSpace.exp (σ • I)) y = A y) →
  ∀ y, y ≠ 0 → antiSelfDualFieldStrength Frame.flat A y = 0
def RotationInvariantConnectionEnergyZero : Prop := ∀ (r s : ℕ) (v : TwoChartConnection r s), v.IsSmoothAntiSelfDual → ContDiffOn ℝ ∞ v.framedAntiSelfDualFieldStrength {0}ᶜ ∧
  ∀ I : ℍ, I ≠ 0 → I.re = 0 → (∀ y, y ≠ 0 → fderiv ℝ v.framedAntiSelfDualFieldStrength y (leftRightMulCLM I 1 y) = 0) → v.energy = 0
def InfiniteStabilizerHasInfinitesimalGenerator : Prop := ∀ (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] (f : RealFourSpace → W),
  DifferentiableOn ℝ f {0}ᶜ → {h : ℍ | ‖h‖ = 1 ∧ ∀ y, y ≠ 0 → f (leftRightMulCLM h 1 y) = f y}.Infinite →
  ∃ I : ℍ, I ≠ 0 ∧ I.re = 0 ∧ ∀ y, y ≠ 0 → fderiv ℝ f y (leftRightMulCLM I 1 y) = 0
def PositiveEnergyExistsRationalRotationDeriv : Prop := ∀ (r s : ℕ) (v : TwoChartConnection r s), v.IsSmoothAntiSelfDual → 0 < v.energy →
  ∃ (h : ℍ) (ρ q : ℚ) (a : Fin 3) (α : GaugeAlgebraBasisIndex r s), ‖h‖ = 1 ∧ 0 < ρ ∧
    v.framedAntiSelfDualFieldStrength (leftRightMulCLM h 1 (EuclideanSpace.single 0 (ρ : ℝ))) a α = q ∧ ∃ b : Fin 3, deriv (fun σ : ℝ =>
      v.framedAntiSelfDualFieldStrength (leftRightMulCLM (h * NormedSpace.exp (σ • imaginaryUnits b)) 1 (EuclideanSpace.single 0 (ρ : ℝ))) a α) 0 ≠ 0

end MonopoleEquations
