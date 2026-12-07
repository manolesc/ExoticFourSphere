import MonopoleEquations.ThinTubeGluing.DeformationOperatorProperties
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace DeckPeriodicTubeSolutions

def normalizedOneAdd (ξ : GaugeAlgebra) : GaugeAmbientAlgebra 2 2 :=
  (fun i => ‖1 + (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 i‖⁻¹ • (1 + (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).1 i),
   fun j => ‖1 + (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 j‖⁻¹ • (1 + (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ).2 j))

def seedSlice (y : Fin 4 → ℝ) (x : RealFourSpace) : Set MatterSpace := {φ | ∀ ξ : GaugeAlgebra, ⟪infinitesimalRepresentation ξ (rotatingSeedOfType y x), φ⟫ = 0}

def linearizationError {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W']
    (N : RealFourSpace → W → W') (Φ φ : RealFourSpace → W) (x : RealFourSpace) : W' :=
  N x (Φ x + φ x) - N x (Φ x) - fderiv ℝ (N x) (Φ x) (φ x)

structure IsModelData (y : Fin 4 → ℝ) (δ R : ℝ) (z : ℂ → FieldSpace) (N₀ : RealFourSpace → MatterSpace → EquationSpace) : Prop where
  mem_positiveClassTypes : y ∈ positiveClassTypes
  two_le_radius : 2 ≤ R
  contDiff_field : ContDiff ℝ ∞ z
  contDiff_rhs : ContDiff ℝ ∞ fun p : RealFourSpace × MatterSpace => N₀ p.1 p.2
  rhs_eq_zero_of_ten_le_norm : ∀ x v, 10 ≤ ‖v‖ → N₀ x v = 0
  norm_sub_rotatingSeed_lt : ∀ x, R ≤ threeHalvesRadius x → threeHalvesRadius x ≤ R + 6 → ‖(pullback z x).snd - rotatingSeedOfType y x‖ < δ

structure IsExactZeroNearModel (y : Fin 4 → ℝ) (δ R θ : ℝ) (z : ℂ → FieldSpace) (N₀ : RealFourSpace → MatterSpace → EquationSpace) (L : DeckLattice) (ρ : ℝ) (e : Frame)
    (N : RealFourSpace → MatterSpace → EquationSpace) (c : RealFourSpace → FieldSpace) : Prop where
  isTubeBackground : IsTubeBackground L ρ e N
  frame_isSmoothOn : e.IsSmoothOn (tube ρ)
  add_six_lt_radius : R + 6 < ρ
  isCloseToModel : IsCloseToModel 12 θ (R + 6) N₀ L e N
  solvesOn : SolvesOn e N (tube ρ) c
  isDeckEquivariantField : IsDeckEquivariantField L ρ (typeIsotropy y) c
  jetNormLeOn_sub_pullback : JetNormLeOn (box 4 (R + 6)) 12 θ (c - pullback z)
  isUnitaryGauge : ∀ x, R ≤ threeHalvesRadius x → threeHalvesRadius x ≤ R + 6 → IsUnitaryGaugeOfType y δ x (c x).snd

structure IsUnitaryPerturbedZero (y : Fin 4 → ℝ) (δ R : ℝ) (L : DeckLattice) (ρ : ℝ) (e : Frame) (N : RealFourSpace → MatterSpace → EquationSpace) (c v : RealFourSpace → FieldSpace) :
    Prop where
  solvesOn_add : SolvesOn e N (tube ρ) (c + v)
  isDeckEquivariantField : IsDeckEquivariantField L ρ (typeIsotropy y) v
  isUnitaryGauge_add : ∀ x, R + 2 ≤ threeHalvesRadius x → threeHalvesRadius x ≤ R + 6 → IsUnitaryGaugeOfType y δ x ((c + v) x).snd

structure IsBalancedSliceCorrection (y : Fin 4 → ℝ) (R κ : ℝ) (L : DeckLattice) (ρ : ℝ) (e : Frame) (c v : RealFourSpace → FieldSpace) (ξ : RealFourSpace → GaugeAlgebra) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ ξ (tube ρ)
  isDeckEquivariantGaugeAlgebra : IsDeckEquivariantGaugeAlgebra L ρ (typeIsotropy y) ξ
  balancedGaugeCondition_eq_zero : ∀ x ∈ tube (R + 6), balancedGaugeCondition e c (v - infinitesimalGaugeAction e c ξ) x = 0
  normalizedIntegral_sq_le : L.normalizedIntegral 0 (R + 6) (fun x => ‖v x - infinitesimalGaugeAction e c ξ x‖ ^ 2) ≤ κ

structure IsEquivariantGaugeTrivialFar (L : DeckLattice) (ρ : ℝ) (h : GaugeAmbientAlgebra 2 2) (R : ℝ) (g : RealFourSpace → GaugeAmbientAlgebra 2 2) : Prop where
  isSmoothUnitaryOn : IsSmoothUnitaryOn g (tube ρ)
  equivariant : ∀ x ∈ tube ρ, g x * h = h * g (L.screwMotion x) ∧ g x = g (L.translation x)
  eq_one_of_le_threeHalvesRadius : ∀ x ∈ tube ρ, R ≤ threeHalvesRadius x → g x = 1
end DeckPeriodicTubeSolutions
open DeckPeriodicTubeSolutions

def NormalizedOneAddIsGaugeChart : Prop := ContDiff ℝ ∞ normalizedOneAdd ∧ normalizedOneAdd 0 = 1 ∧ HasFDerivAt normalizedOneAdd InfinitesimalGaugeAlgebra.toGaugeAlgebra 0 ∧
  (∀ ξ, normalizedOneAdd ξ ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ ‖normalizedOneAdd ξ - 1‖ ≤ 2 * ‖ξ‖) ∧
  ∀ h ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ ξ, normalizedOneAdd (InfinitesimalGaugeAlgebra.adjointAction h ξ) = h * normalizedOneAdd ξ * star h

def JetProductRuleBound : Prop :=
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ k : ℕ, ∃ C, 0 ≤ C ∧ ∀ (U : Set RealFourSpace) (M : ℝ) (f : RealFourSpace → W) (x : RealFourSpace), IsOpen U →
  x ∈ U → ContDiffOn ℝ ∞ f U →
  (∀ b : RealFourSpace → W →L[ℝ] W', ContDiffOn ℝ ∞ b U → (∀ j ≤ k, ‖iteratedFDeriv ℝ j b x‖ ≤ M) →
    jetNormSq k (fun y => b y (f y)) x ≤ C * M ^ 2 * jetNormSq k f x) ∧
  ∀ (a : RealFourSpace → (RealFourSpace →L[ℝ] W) →L[ℝ] W') (b : RealFourSpace → W →L[ℝ] W'), ContDiffOn ℝ ∞ a U → ContDiffOn ℝ ∞ b U →
    (∀ j ≤ k, ‖iteratedFDeriv ℝ j a x‖ ≤ M ∧ ‖iteratedFDeriv ℝ j b x‖ ≤ M) →
    jetNormSq k (firstOrderOp a b f) x ≤ C * M ^ 2 * jetNormSq (k + 1) f x

def ParametricVanishingCompositionBound : Prop :=
  ∀ (W₀ : Type) [NormedAddCommGroup W₀] [InnerProductSpace ℝ W₀] [FiniteDimensional ℝ W₀],
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (K K' U : Set RealFourSpace) (k : ℕ) (ρ : ℝ) (n : RealFourSpace × W₀ × W → W'),
  CompactNesting K K' U → 8 ≤ k → 0 < ρ → ContDiffOn ℝ ∞ n (U ×ˢ ball 0 ρ ×ˢ ball 0 ρ) →
  (∀ x ∈ U, ∀ w ∈ ball (0 : W₀) ρ, n (x, w, 0) = 0) →
  ∃ η > 0, ∃ C, 0 ≤ C ∧ ∀ (V : Set RealFourSpace) (w : RealFourSpace → W₀) (f : RealFourSpace → W), IsOpen V → K' ⊆ V → ContDiffOn ℝ ∞ w V →
    ContDiffOn ℝ ∞ f V → integralJetNormSq K' k w ≤ η → integralJetNormSq K' k f ≤ η → integralJetNormSq K k (fun x => n (x, w x, f x)) ≤ C * integralJetNormSq K' k f

def LinearizationErrorBilinearFactorization : Prop :=
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ M : ℝ, ∃ C, 0 ≤ C ∧ ∀ (U : Set RealFourSpace) (N : RealFourSpace → W → W') (Φ φ : RealFourSpace → W),
  IsOpen U → ContDiffOn ℝ ∞ (fun p : RealFourSpace × W => N p.1 p.2) (U ×ˢ univ) → ContDiffOn ℝ ∞ Φ U →
  ContDiffOn ℝ ∞ φ U → ∃ m : RealFourSpace → W →L[ℝ] W →L[ℝ] W', ContDiffOn ℝ ∞ m U ∧
    (∀ x ∈ U, linearizationError N Φ φ x = m x (φ x) (φ x)) ∧
    ∀ x ∈ U, (∀ v, ∀ j ≤ 10, ‖iteratedFDeriv ℝ j (fun p : RealFourSpace × W => N p.1 p.2) (x, v)‖ ≤ M) →
      (∀ j ≤ 8, ‖iteratedFDeriv ℝ j Φ x‖ ≤ M) → jetNormSq 4 φ x ≤ 1 →
      ∀ i ≤ 8, ‖iteratedFDeriv ℝ i m x‖ ^ 2 ≤ C * (1 + jetNormSq i φ x)

def LinearizationErrorQuadraticBound : Prop :=
  ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W],
  ∀ (W' : Type) [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] [FiniteDimensional ℝ W'],
  ∀ (K K' U₀ : Set RealFourSpace) (M : ℝ), CompactNesting K K' U₀ → ∃ η > 0, ∃ C, 0 ≤ C ∧
  ∀ (U : Set RealFourSpace) (N : RealFourSpace → W → W') (Φ φ : RealFourSpace → W), IsOpen U → K' ⊆ U →
  ContDiffOn ℝ ∞ (fun p : RealFourSpace × W => N p.1 p.2) (U ×ˢ univ) → ContDiffOn ℝ ∞ Φ U → ContDiffOn ℝ ∞ φ U →
  (∀ x ∈ K', ∀ v, ∀ j ≤ 10, ‖iteratedFDeriv ℝ j (fun p : RealFourSpace × W => N p.1 p.2) (x, v)‖ ≤ M) →
  JetNormLeOn K' 8 M Φ → integralJetNormSq K' 9 φ ≤ η → integralJetNormSq K 8 (linearizationError N Φ φ) ≤ C * integralJetNormSq K' 9 φ ^ 2

def RotatingSeedSliceProperties : Prop := ∃ δ₁ > 0, ∃ K > 0, ∀ y ∈ positiveClassTypes, ContDiffOn ℝ ∞ (rotatingSeedOfType y) {x | planeComplexCoord x ≠ 0} ∧
  typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2) ∧
  (∀ δ x v, IsUnitaryGaugeOfType y δ x v ↔ v - rotatingSeedOfType y x ∈ seedSlice y x ∧ ‖v - rotatingSeedOfType y x‖ < δ) ∧
  (∀ (L : DeckLattice) x, planeComplexCoord x ≠ 0 → rotatingSeedOfType y x = bifundamentalDoubletFirstRep.positiveAction (rotationLift thirdTurnAngle (typeIsotropy y)) (rotatingSeedOfType y (L.screwMotion x)) ∧ rotatingSeedOfType y x = rotatingSeedOfType y (L.translation x)) ∧
  (∀ x v g, g ∈ unitary (GaugeAmbientAlgebra 2 2) → IsUnitaryGaugeOfType y δ₁ x v → IsUnitaryGaugeOfType y δ₁ x (bifundamentalDoubletFirstRep.groupAction g v) → g ∈ ineffectiveKernel) ∧
  (∀ x w, ‖w‖ < δ₁ → ∀ ξ : GaugeAlgebra, ‖ξ‖ ≤ K * ‖infinitesimalRepresentation ξ (rotatingSeedOfType y x + w)‖ ∧ (infinitesimalRepresentation ξ (rotatingSeedOfType y x + w) ∈ seedSlice y x → ξ = 0)) ∧
  ∃ (Xi : RealFourSpace × MatterSpace → MatterSpace →L[ℝ] GaugeAlgebra) (Ze : RealFourSpace × MatterSpace → GaugeAlgebra),
    ContDiffOn ℝ ∞ Xi ({x | planeComplexCoord x ≠ 0} ×ˢ ball 0 δ₁) ∧ ContDiffOn ℝ ∞ Ze ({x | planeComplexCoord x ≠ 0} ×ˢ ball 0 δ₁) ∧
    ∀ x w, planeComplexCoord x ≠ 0 → ‖w‖ < δ₁ → (∀ φ, φ - infinitesimalRepresentation (Xi (x, w) φ) (rotatingSeedOfType y x + w) ∈ seedSlice y x) ∧
      bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (Ze (x, w))) (rotatingSeedOfType y x + w) - rotatingSeedOfType y x ∈ seedSlice y x ∧
      ‖bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd (Ze (x, w))) (rotatingSeedOfType y x + w) - rotatingSeedOfType y x‖ ≤ K * ‖w‖ ∧ ‖Ze (x, w)‖ ≤ K * ‖w‖ ∧
      ∀ η : GaugeAlgebra, ‖η‖ ≤ K * δ₁ → bifundamentalDoubletFirstRep.groupAction (normalizedOneAdd η) (rotatingSeedOfType y x + w) - rotatingSeedOfType y x ∈ seedSlice y x → η = Ze (x, w)

def ExactZeroUniformBounds : Prop := ∀ y δ R z N₀ (θ' : ℝ), IsModelData y δ R z N₀ → 0 < θ' → ∃ θ > 0, ∃ C : ℝ, ∀ L ρ e N c,
  IsExactZeroNearModel y δ R θ z N₀ L ρ e N c → JetNormLeOn (box 4 (R + 6)) 12 C e ∧ JetNormLeOn (box 4 (R + 6)) 12 C c ∧
  (∀ x ∈ box 4 (R + 6), ∀ v, ∀ j ≤ 12, ‖iteratedFDeriv ℝ j (fun p : RealFourSpace × MatterSpace => N p.1 p.2) (x, v)‖ ≤ C) ∧
  ∃ (a : RealFourSpace → (RealFourSpace →L[ℝ] GaugeAlgebra) →L[ℝ] CotangentTensor GaugeAlgebra) (b : RealFourSpace → GaugeAlgebra →L[ℝ] CotangentTensor GaugeAlgebra), ContDiffOn ℝ ∞ a (tube ρ) ∧
    ContDiffOn ℝ ∞ b (tube ρ) ∧ JetNormLeOn (box 4 (R + 6)) 8 θ' a ∧ JetNormLeOn (box 4 (R + 6)) 8 θ' b ∧
    ∀ ξ : RealFourSpace → GaugeAlgebra, ∀ x ∈ tube ρ, covariantDeriv e (adjointConnection (potentialPart c)) ξ x = covariantDeriv branchedCoverMetric.orthonormalFrame (adjointConnection (potentialPart (pullback z))) ξ x - firstOrderOp a b ξ x

def DeckPeriodicTubeSolutions.farAnnulus (R : ℝ) : Set RealFourSpace := {x | R + 2 < threeHalvesRadius x ∧ threeHalvesRadius x < R + 6}

def FarZoneOperatorRepresentation : Prop := ∃ δ₂ > 0, ∀ δ ≤ δ₂, ∀ y R z N₀, IsModelData y δ R z N₀ → ∃ θ > 0, ∃ C : ℝ, ∀ L ρ e N c,
  IsExactZeroNearModel y δ R θ z N₀ L ρ e N c →
  ∃ (a : RealFourSpace → (RealFourSpace →L[ℝ] FieldSpace) →L[ℝ] FieldSpace) (b : RealFourSpace → FieldSpace →L[ℝ] FieldSpace) (X : RealFourSpace → MatterSpace →L[ℝ] GaugeAlgebra),
    ContDiffOn ℝ ∞ a (farAnnulus R) ∧ ContDiffOn ℝ ∞ b (farAnnulus R) ∧ ContDiffOn ℝ ∞ X (farAnnulus R) ∧
    JetNormLeOn (farAnnulus R ∩ box 4 (R + 6)) 8 C a ∧ JetNormLeOn (farAnnulus R ∩ box 4 (R + 6)) 8 C b ∧
    JetNormLeOn (farAnnulus R ∩ box 4 (R + 6)) 9 C X ∧
    ∀ v ξ, IsUnitaryPerturbedZero y δ R L ρ e N c v → ContDiffOn ℝ ∞ ξ (tube ρ) → ∀ x ∈ farAnnulus R,
      ξ x = -X x (v x - infinitesimalGaugeAction e c ξ x).snd ∧ v x = firstOrderOp a b (v - infinitesimalGaugeAction e c ξ) x

def GaugeActionExpansionBound : Prop := ∀ (K K' U₀ : Set RealFourSpace) (M : ℝ), CompactNesting K K' U₀ → ∃ η₀ > 0, ∃ C, 0 ≤ C ∧
  ∀ (U : Set RealFourSpace) (e : Frame) (c v : RealFourSpace → FieldSpace) (η : RealFourSpace → GaugeAlgebra), K' ⊆ U → e.IsSmoothOn U → ContDiffOn ℝ ∞ c U →
  ContDiffOn ℝ ∞ v U → ContDiffOn ℝ ∞ η U → JetNormLeOn K' 9 M e → JetNormLeOn K' 9 M c → integralJetNormSq K' 9 η ≤ η₀ →
  mixedIntegralJetNormSq K' 8 v ≤ η₀ →
  mixedIntegralJetNormSq K 8 (fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + v) - c - v - infinitesimalGaugeAction e c η) ≤ C * (integralJetNormSq K' 9 η + mixedIntegralJetNormSq K' 8 v) ^ 2 ∧
  mixedIntegralJetNormSq K 8 (fieldGaugeTransform e (normalizedOneAdd ∘ η) (c + v) - c) ≤ C * (integralJetNormSq K' 9 η + mixedIntegralJetNormSq K' 8 v)

def SliceComponentEstimates : Prop := ∃ δ₂ > 0, ∀ δ ≤ δ₂, ∀ y R z N₀, IsModelData y δ R z N₀ → ∃ ε > 0, ∃ C, 0 ≤ C ∧
  ∀ L ρ e N c v, IsExactZeroNearModel y δ R ε z N₀ L ρ e N c → IsUnitaryPerturbedZero y δ R L ρ e N c v → mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ≤ ε →
    JetNormLeOn (annularBox 4 (R + 2) (R + 6)) 9 ε v →
    (∀ κ ξ, κ ≤ ε → IsBalancedSliceCorrection y R κ L ρ e c v ξ →
      integralJetNormSq (box 1 (R + 5)) 9 (v - infinitesimalGaugeAction e c ξ) ≤ C * (κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ^ 2) ∧
      mixedIntegralJetNormSq (box 1 (R + 5)) 8 v + integralJetNormSq (box 1 (R + 5)) 9 ξ ≤ C * (κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v))

def ExistsGaugeQuadraticImprovement : Prop := ∃ δ₂ > 0, ∀ δ ≤ δ₂, ∀ y R z N₀, IsModelData y δ R z N₀ → ∃ ε > 0, ∃ C, 0 ≤ C ∧
  ∀ L ρ e N c v, IsExactZeroNearModel y δ R ε z N₀ L ρ e N c → IsUnitaryPerturbedZero y δ R L ρ e N c v → mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ≤ ε →
    JetNormLeOn (annularBox 4 (R + 2) (R + 6)) 9 ε v →
    (∀ κ ξ, κ ≤ ε → IsBalancedSliceCorrection y R κ L ρ e c v ξ → ∃ g, IsEquivariantGaugeTrivialFar L ρ (typeIsotropy y) (R + 2) g ∧
      mixedIntegralJetNormSq (box 1 (R + 3)) 8 (fieldGaugeTransform e g (c + v) - c) ≤ C * (κ + mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ^ 2))

def UniqueUpToGaugeOnTube : Prop := ∃ δ₂ > 0, ∀ δ ≤ δ₂, ∀ y R z N₀, IsModelData y δ R z N₀ → ∃ ε > 0, ∃ C, 0 ≤ C ∧
  ∀ L ρ e N c v, IsExactZeroNearModel y δ R ε z N₀ L ρ e N c → IsUnitaryPerturbedZero y δ R L ρ e N c v → mixedIntegralJetNormSq (box 1 (R + 3)) 8 v ≤ ε →
    JetNormLeOn (annularBox 4 (R + 2) (R + 6)) 9 ε v →
    ((∀ g, IsEquivariantGaugeTrivialFar L ρ (typeIsotropy y) (R + 2) g →
      mixedIntegralJetNormSq (box 1 (R + 3)) 8 (fieldGaugeTransform e g (c + v) - c) ≤ mixedIntegralJetNormSq (box 1 (R + 3)) 8 v →
      ∃ ξ, IsBalancedSliceCorrection y R (ε * mixedIntegralJetNormSq (box 1 (R + 3)) 8 (fieldGaugeTransform e g (c + v) - c)) L ρ e c (fieldGaugeTransform e g (c + v) - c) ξ) →
    ∃ g, IsEquivariantGaugeTrivialFar L ρ (typeIsotropy y) (R + 2) g ∧ ∀ x ∈ tube (R + 3), fieldGaugeTransform e g (c + v) x = c x)
end MonopoleEquations
