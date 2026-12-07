import MonopoleEquations.BubblingCompactness.ConcentrationCompactnessStatements
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

structure JetDensityInequalitiesOfLowerJets (C : ℕ → ℝ → ℝ → ℝ) (N : ℕ) (e : Frame) (S : Set RealFourSpace) (j : ℕ → RealFourSpace → ℝ) : Prop where
  frame_isSmoothOn : e.IsSmoothOn S
  contDiffOn : ∀ k, ContDiffOn ℝ ∞ (j k) S
  nonneg : ∀ k, ∀ x ∈ S, 0 ≤ j k x
  frameGradientSq_le : ∀ k ≤ N, ∀ x ∈ S, frameGradientSq e (j k) x ≤ 4 * j k x * j (k + 1) x
  frameSumSecondDeriv_ge : ∀ k ≤ N, ∀ ε > 0, ∀ M, ∀ x ∈ S, ∀ t, 1 ≤ t → (∀ i < k, j i x ≤ M) →
    j k x ≤ t ^ (2 * k + 4) → (2 - ε) * j (k + 1) x - C k ε M * t ^ (2 * k + 6) ≤ frameSumSecondDeriv e (j k) x

def HigherJetInteriorBound : Prop := (∀ C N e S j, JetDensityInequalitiesOfLowerJets C N e S j → JetDensityInequalities (fun k ε => C k ε 0) 0 e S 1 j) ∧
  ∀ (K M ρ : ℝ) (C : ℕ → ℝ → ℝ → ℝ) (k : ℕ), 0 < ρ → ρ ≤ 1 → ∃ C' : ℝ, ∀ (e : Frame)
  (j : ℕ → RealFourSpace → ℝ) (x : RealFourSpace), FrameBoundedOn e (ball x ρ) 1 K → JetDensityInequalitiesOfLowerJets C k e (ball x ρ) j →
  (∀ y ∈ ball x ρ, j 0 y ≤ M) → j k x ≤ C'

section
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W]
structure SmoothBoundedNonlinearity (N : RealFourSpace × V → W) (U : Set RealFourSpace) (d : ℕ) (K : ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ N (U ×ˢ univ)
  norm_iteratedFDeriv_le : ∀ j ≤ d, ∀ x ∈ U, ∀ v, ‖v‖ ≤ K → ‖iteratedFDeriv ℝ j N (x, v)‖ ≤ K
end

def EquivariantCovariantJetChainRule : Prop := ∀ (L V W : Type) [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] (ρ : L →L[ℝ] V →L[ℝ] V)
  (ρ' : L →L[ℝ] W →L[ℝ] W) (d : ℕ) (K : ℝ), ∃ C : ℝ, ∀ (e : Frame) (U : Set RealFourSpace) (a : RealFourSpace → Fin 4 → L)
  (Φ : RealFourSpace → V) (N : RealFourSpace × V → W), e.IsSmoothOn U → FrameBoundedOn e U d K → ContDiffOn ℝ ∞ a U →
  ContDiffOn ℝ ∞ Φ U → SmoothBoundedNonlinearity N U d K →
  (∀ x ∈ U, ∀ v ξ, fderiv ℝ N (x, v) (0, ρ ξ v) = ρ' ξ (N (x, v))) →
  ∀ x ∈ U, ‖Φ x‖ ≤ K → ∀ T, 1 ≤ T → ∀ I : List (Fin 4), I.length ≤ d →
  (∀ J : List (Fin 4), 1 ≤ J.length → J.length ≤ I.length →
    ‖iteratedCovariantDerivAlong e (fun y i => ρ (a y i)) J Φ x‖ ≤ T ^ J.length) →
  ‖iteratedCovariantDerivAlong e (fun y i => ρ' (a y i)) I (fun y => N (y, Φ y)) x‖ ≤ C * T ^ I.length

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
structure LocalConfiguration.IsPerturbedSolution (P : QuaternionicRepresentation r s V) (τ : GaugeFactor r s → ℝ) (D : LocalConfiguration r s V)
    (NF : Fin 3 → RealFourSpace × V → InfinitesimalGaugeAlgebra r s) (ND : RealFourSpace × V → V) (d : ℕ) (K : ℝ) : Prop where
  isSmooth : D.IsSmooth
  frameBoundedOn : FrameBoundedOn D.frame D.domain d K
  curvatureNonlinearity_bounded : ∀ a, SmoothBoundedNonlinearity (NF a) D.domain d K
  spinorNonlinearity_bounded : SmoothBoundedNonlinearity ND D.domain d K
  curvatureNonlinearity_equivariant : ∀ a, ∀ x ∈ D.domain, ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ v, NF a (x, P.groupAction g v) = InfinitesimalGaugeAlgebra.adjointAction g (NF a (x, v))
  spinorNonlinearity_equivariant : ∀ x ∈ D.domain, ∀ g ∈ unitary (GaugeAmbientAlgebra r s), ∀ v, ND (x, P.groupAction g v) = P.groupAction g (ND (x, v))
  norm_spinor_le : ∀ x ∈ D.domain, ‖D.spinor x‖ ≤ K
  curvatureResidual_eq : ∀ a, ∀ x ∈ D.domain, D.curvatureResidual P τ a x = NF a (x, D.spinor x)
  chiralOperator_eq : ∀ x ∈ D.domain, P.chiralOperator D.frame D.potential D.spinor x = ND (x, D.spinor x)

def BackgroundJetBoundOfFieldJets : Prop := ForallRepresentation fun r s V _ _ P τ => ∀ (k : ℕ) (K M : ℝ), ∃ C : ℝ, 1 ≤ C ∧
  ∀ (D : LocalConfiguration r s V) NF ND, D.IsPerturbedSolution P τ NF ND (k + 3) K → ∀ x ∈ D.domain, ∀ t, 1 ≤ t →
  (∀ i < k, D.jetNormSq P i x ≤ M) → D.jetNormSq P k x ≤ t ^ (2 * k + 4) →
  D.jetNormSq P (k + 1) x ≤ t ^ (2 * k + 6) → D.BackgroundJetBound P τ (k + 3) x (C * t) ∧ D.FieldJetBound P (k + 3) x (C * t)

def PerturbedJetDensityInequalities : Prop := ForallRepresentation fun r s V _ _ P τ => ∀ K : ℝ, ∃ C : ℕ → ℝ → ℝ → ℝ,
  ∀ (D : LocalConfiguration r s V) NF ND (N : ℕ), D.IsPerturbedSolution P τ NF ND (N + 3) K → JetDensityInequalitiesOfLowerJets C N D.frame D.domain (D.jetNormSq P)

def PerturbedEpsilonRegularity : Prop := ForallRepresentation fun r s V _ _ P τ => ∀ K : ℝ, ∃ ε C₀ : ℝ, 0 < ε ∧ ∀ (ρ : ℝ) (k : ℕ),
  0 < ρ → ρ ≤ 1 → ∃ t : ℝ, ∀ (D : LocalConfiguration r s V) NF ND (x : RealFourSpace), D.domain = ball x ρ →
  D.IsPerturbedSolution P τ NF ND (k + 3) K → IntegrableOn (D.jetNormSq P 0) (ball x ρ) → D.energy P (ball x ρ) ≤ ε →
  D.jetNormSq P 0 x ≤ C₀ * (ρ ^ 2 + D.energy P (ball x ρ) / ρ ^ 4) ∧
    ∀ y ∈ ball x (ρ / 2), D.FieldJetBound P (k + 2) y t

end MonopoleEquations
