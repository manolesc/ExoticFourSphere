import MonopoleEquations.ThinTubeGluing.TubeChartPullback
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Filter Set Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions
namespace DeckPeriodicTubeSolutions
def IsSlice (Ψ φ : MatterSpace) : Prop := ∀ ξ : GaugeAlgebra, ⟪bifundamentalDoubletFirstRep.infinitesimalAction ξ Ψ, φ⟫ = 0
def matterCurrent (Ψ : MatterSpace) (v : FieldSpace) : RealFourSpace := WithLp.toLp 2 fun i => ⟪bifundamentalDoubletFirstRep.symbol i v.snd, ∑ j, bifundamentalDoubletFirstRep.symbol j (bifundamentalDoubletFirstRep.infinitesimalAction (v.fst j) Ψ)⟫
def linearUnitarizer (Ψ Φ : MatterSpace) : MatterSpace →L[ℝ] GaugeAlgebra :=
  (ContinuousLinearMap.adjoint (bifundamentalDoubletFirstRep.infinitesimalAction.flip Ψ) ∘L bifundamentalDoubletFirstRep.infinitesimalAction.flip Φ).inverse ∘L
    ContinuousLinearMap.adjoint (bifundamentalDoubletFirstRep.infinitesimalAction.flip Ψ)
structure IsNormalizedModelSolution (R₁ R₂ : ℝ) (e : ℂ → BoundedPolynomialMap) (y : Fin 4 → ℝ) (δ R : ℝ) (z : ℂ → FieldSpace) : Prop where
  radius_bounds : 2 ≤ R₁ ∧ R₁ ≤ R₂ ∧ R₂ + 4 ≤ R
  perturbation_admissible : AdmissiblePerturbation R₁ R₂ (-Real.pi) e
  type_mem_typical : y ∈ positiveClassTypes
  isEquivariantFiniteDefectSolution : IsEquivariantFiniteDefectSolution 1 3 (R₁ ^ (2 / 3 : ℝ)) (polynomialToBranchedFrame e) (typeIsotropy y) z
  hasTrivialEquivariantKernel : HasTrivialEquivariantKernel 1 3 (polynomialToBranchedFrame e) (typeIsotropy y) z
  isUnitaryGauge_far : ∀ x, R - 2 ≤ threeHalvesRadius x → IsUnitaryGaugeOfType y δ x (pullback z x).snd ∧ ‖pullback z x - toBranchedFrame y hyperbolicProductSeed (planeComplexCoord x)‖ < δ
end DeckPeriodicTubeSolutions

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
structure ConformalStructureData.IsLocallySeedEquivalent (S : ConformalStructureData B) (O : Set X) (c₀ : Configuration 𝒜 2 2 RepresentationSpace) : Prop where
  isConfigurationOver : S.metric.IsSmoothConfigurationOn O c₀
  locallyGaugeEquivalent_seed : ∀ a, ((S.metric.localConfiguration c₀ a).restrict (𝒜.chartTargetOver O a)).IsLocallyGaugeEquivalent (seedPotential (S.metric.frame a) (𝒜.localize S.conformalFactor a)) fun _ => firstRepBasePointAtOne
def IsUnitaryGaugeOver (c₀ c : Configuration 𝒜 2 2 RepresentationSpace) (O : Set X) (δ : ℝ) : Prop := ∀ a, ∀ x ∈ 𝒜.chartTargetOver O a,
  IsSlice (c₀.matterField a x) (c.matterField a x - c₀.matterField a x) ∧ ‖c.matterField a x - c₀.matterField a x‖ ≤ δ
structure ConformalStructureData.PairingHypotheses (S : ConformalStructureData B) (Ω O : Set X) (lam : X → ℝ) (Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (θ₀ : ℝ) : Prop where
  admissible : S.Admissible Ω
  isOpen_and_subset : IsOpen O ∧ O ⊆ Ω
  contMDiff_and_mem_of_ne_one : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ lam ∧ ∀ p, lam p ≠ 1 → p ∈ Ω
  admissible_perturbation : IsEquivariantPointwisePerturbation B fun _ => Xp
  cutoff_eq_one_and_one_le : ∀ p ∈ O, S.cutoff p = 1 ∧ 1 ≤ lam p
  error_le_mul_weight : ∀ a, ∀ x ∈ 𝒜.chartTargetOver O a, ‖quarterComplexGradient (S.metric.frame a) (𝒜.localize S.conformalFactor a) x‖ + ‖(S.metric.frame a).connectionFormJKPart x‖ ≤ θ₀ * 𝒜.localize lam a x ∧
    ∀ v, ‖fderiv ℝ (Xp a x) v‖ ≤ θ₀
namespace TubeCoveringChart
variable {S : ConformalStructureData B} {Ω : Set X} {L : DeckLattice} {ρ : ℝ} (T : TubeCoveringChart S.metric Ω L ρ)
def farZone (R : ℝ) : Set X := {p | R < T.radius p}
structure IsAdapted : Prop where
  admissible : S.Admissible Ω
  locallyConstant_and_cutoff_eq_zero : ∀ x ∈ tube ρ, (S.conformalFactor =ᶠ[𝓝 (T.coveringMap x)] fun _ => S.conformalFactor (T.coveringMap x)) ∧ (threeHalvesRadius x ≤ 1 → S.cutoff (T.coveringMap x) = 0)
  farZone_one_subset : T.farZone 1 ⊆ Ω
structure IsRealization (y : Fin 4 → ℝ) (R : ℝ) (H : RealFourSpace → GaugeAmbientAlgebra 2 2) (c₀ : Configuration 𝒜 2 2 RepresentationSpace) : Prop where
  isDeckGaugeIntertwiner : IsDeckGaugeIntertwiner L ρ (typeIsotropy y) screwMotionLift H
  seed_on_farZone : S.IsLocallySeedEquivalent (T.farZone R) c₀
  pullbackConfig_eq : ∀ x ∈ tube ρ, R < threeHalvesRadius x → T.pullbackConfig c₀ x = fieldGaugeTransform branchedCoverMetric.orthonormalFrame H (pullback (toBranchedFrame y hyperbolicProductSeed)) x
structure IsGluedSolution (n : RepresentationSpace → RankTwoGaugeAlgebra) (lam : X → ℝ) (Xp : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (θ₀ R J θ : ℝ) (e : ℂ → BoundedPolynomialMap) (y : Fin 4 → ℝ)
    (zU : ℂ → FieldSpace) (H : RealFourSpace → GaugeAmbientAlgebra 2 2) (c₀ z : Configuration 𝒜 2 2 RepresentationSpace) : Prop where
  isAdapted : T.IsAdapted
  pairingHypotheses : S.PairingHypotheses Ω (T.farZone (R - 1)) lam Xp θ₀
  isRealization : T.IsRealization y (R - 1) H c₀
  radius_add_one_lt : J + 1 < ρ
  isCloseToModel : IsCloseToModel 12 θ J (rhsFromZetaFrame (fibreCutoffPolynomial e)) L branchedCoverMetric.orthonormalFrame (T.pullbackPerturbation (S.pinnedPerturbation n 1 lam + Xp))
  isPerturbedSolution : S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) z
  unitaryGauge : IsUnitaryGaugeOver c₀ z (T.farZone (R - 1)) θ₀
  norm_sub_le : ∀ a, ∀ x ∈ 𝒜.chartTargetOver (T.farZone (R - 1)) a, ‖z.toFields a x - c₀.toFields a x‖ ≤ θ₀
  fieldGaugeTransform_eq_pullback : ∀ x ∈ tube (J + 1), fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig z) x = pullback zU x
end TubeCoveringChart
end

def ResidualPairingEstimate : Prop := ∃ m > 0, ∃ K > 0, ∀ e U f (lam : RealFourSpace → ℝ) a φ, IsUnitaryGauge e U f a φ →
  ContDiffOn ℝ ∞ (fun y => symbolPairingCurrent (a y) (φ y)) U ∧ ∀ x ∈ U, ‖symbolPairingCurrent (a x) (φ x)‖ ≤ K * ‖a x‖ * ‖φ x‖ ∧
  m * (‖a x‖ ^ 2 + lam x ^ 2 * ‖φ x‖ ^ 2) ≤ -divergence e (0 : Connection ℝ) (fun y => symbolPairingCurrent (a y) (φ y)) x +
    K * (‖principalSymbol bifundamentalDoubletFirstRep.symbol (seedCovariantDeriv e f φ x) + ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a x i) firstRepBasePointAtOne)‖ * ‖a x‖ +
      ‖(codiffSelfDualOperator e (adjointConnection (seedPotential e f)) a x).snd - (2 * lam x ^ 2) • bifundamentalDoubletFirstRep.scaledMomentMap firstRepCouplings firstRepBasePointAtOne (φ x)‖ * ‖φ x‖ +
      (‖quarterComplexGradient e f x‖ + ‖e.connectionFormJKPart x‖) * ‖a x‖ * ‖φ x‖)
def DifferencePairingEstimate : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∃ θ₀ > 0, ∃ m > 0, ∃ K > 0, ∀ (e : Frame) (U : Set RealFourSpace) (f lam : RealFourSpace → ℝ)
  (N' : RealFourSpace → MatterSpace → EquationSpace) (c₀ z v : RealFourSpace → FieldSpace), e.IsSmoothOn U → ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ lam U →
  ContDiffOn ℝ ∞ (fun p : RealFourSpace × MatterSpace => N' p.1 p.2) (U ×ˢ univ) →
  (∀ x ∈ U, ∀ g ∈ unitary (GaugeAmbientAlgebra 2 2), ∀ w, N' x (bifundamentalDoubletFirstRep.groupAction g w) = equationSymmetryAction (1, 1, g) (N' x w)) →
  ContDiffOn ℝ ∞ c₀ U → ContDiffOn ℝ ∞ v U → LocalConfiguration.IsLocallyGaugeEquivalent ⟨U, e, potentialPart c₀, spinorPart c₀⟩ (seedPotential e f) (fun _ => firstRepBasePointAtOne) →
  (∀ x ∈ U, 1 ≤ lam x ∧ ‖quarterComplexGradient e f x‖ + ‖e.connectionFormJKPart x‖ ≤ θ₀ * lam x ∧ (∀ w, ‖fderiv ℝ (N' x) w‖ ≤ θ₀) ∧
    IsSlice (c₀ x).snd ((z x).snd - (c₀ x).snd) ∧ ‖z x - c₀ x‖ ≤ θ₀ ∧ IsSlice (c₀ x).snd (v x).snd) →
  SolvesOn e (equationRhs n e f (fun _ => 1) lam + N') U z →
  ((SolvesOn e (equationRhs n e f (fun _ => 1) lam + N') U (z + v) ∧ ∀ x ∈ U, ‖(z x).snd + (v x).snd - (c₀ x).snd‖ ≤ θ₀) ∨
    ∀ x ∈ U, periodicLinearizedEquations e (equationRhs n e f (fun _ => 1) lam + N') z v x = 0) →
  ContDiffOn ℝ ∞ (fun x => matterCurrent (c₀ x).snd (v x)) U ∧ ∀ x ∈ U,
    ‖matterCurrent (c₀ x).snd (v x)‖ ≤ K * ‖(v x).fst‖ * ‖(v x).snd‖ ∧
    m * ‖v x‖ ^ 2 ≤ -divergence e (0 : Connection ℝ) (fun y => matterCurrent (c₀ y).snd (v y)) x
def FarZoneL2Estimate : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∃ θ₀ > 0, ∃ K > 0, ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜), ∀ (S : ConformalStructureData B) (Ω O : Set X) lam Xp c₀ z (v : 𝒜.LocalFamily FieldSpace),
  S.PairingHypotheses Ω O lam Xp θ₀ → S.IsLocallySeedEquivalent O c₀ → S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) z → IsUnitaryGaugeOver c₀ z O θ₀ →
  (∀ a, ∀ x ∈ 𝒜.chartTargetOver O a, ‖z.toFields a x - c₀.toFields a x‖ ≤ θ₀) → B.configCocycle.IsSmoothSectionOn O v →
  ((∃ c, S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) c ∧ IsUnitaryGaugeOver c₀ c O θ₀ ∧ ∀ a, ∀ x ∈ 𝒜.chartTargetOver O a, v a x = c.toFields a x - z.toFields a x) ∨
    ∀ a, ∀ x ∈ 𝒜.chartTargetOver O a, IsSlice (c₀.matterField a x) (v a x).snd ∧
      periodicLinearizedEquations (S.metric.frame a) ((S.pinnedPerturbation n 1 lam + Xp) a) (z.toFields a) (v a) x = 0) →
  ∀ χ : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ → tsupport χ ⊆ O →
    S.weightedIntegral (fun p => χ p ^ 2) (fun a x => ‖v a x‖ ^ 2) ≤
      K * S.metric.frameGeometry.integral fun a x => ‖covariantDeriv (S.metric.frame a) (0 : Connection ℝ) (𝒜.localize χ a) x‖ ^ 2 * ‖(v a x).snd‖ ^ 2
def ExistsBalancedSliceProjection : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜), ∀ (M : CompatibleMetric B) (z : Configuration 𝒜 2 2 RepresentationSpace), M.IsSmoothConfiguration z → M.HasTrivialStabilizer z → ∀ v : 𝒜.LocalFamily FieldSpace, B.configCocycle.IsSmoothSection v →
  ∃ ξ : 𝒜.LocalFamily GaugeAlgebra, B.adjointCocycle.IsSmoothSection ξ ∧
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, balancedGaugeCondition (M.frame a) (z.toFields a) (v a - infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ a)) x = 0) ∧
    ∀ ξ' : 𝒜.LocalFamily GaugeAlgebra, B.adjointCocycle.IsSmoothSection ξ' → M.frameGeometry.integral (fun a x => ‖v a x - infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ a) x‖ ^ 2) ≤
      6 * M.frameGeometry.integral fun a x => ‖v a x - infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ' a) x‖ ^ 2
def RegularOfKernelTangent : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜), ∀ (M : CompatibleMetric B) (N : 𝒜.LocalFamily (RepresentationSpace → EquationSpace)) (z : Configuration 𝒜 2 2 RepresentationSpace), IsEquivariantPointwisePerturbation B (fun _ => N) →
  B.deformationPair.index M.frameGeometry = 0 → M.IsPerturbedSolution firstRepCouplings 0 N z → M.HasTrivialStabilizer z →
  (∀ v : 𝒜.LocalFamily FieldSpace, B.configCocycle.IsSmoothSection v → (∀ a, ∀ x ∈ 𝒜.chartTarget a, periodicLinearizedEquations (M.frame a) (N a) (z.toFields a) (v a) x = 0) →
    ∃ ξ : 𝒜.LocalFamily GaugeAlgebra, B.adjointCocycle.IsSmoothSection ξ ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a, v a x = infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ a) x) → M.IsRegular firstRepCouplings N z
def SmoothEquivariantSliceCorrection : Prop := ∃ δ > 0, ∃ K > 0, ∃ O : Set (MatterSpace × MatterSpace), IsOpen O ∧ ContDiffOn ℝ ∞ (fun p : MatterSpace × MatterSpace => linearUnitarizer p.1 p.2) O ∧
  (∀ k ∈ unitary (SpinGaugeMonoid 2 2), ∀ Φ, ‖Φ - bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne‖ ≤ δ → (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne, Φ) ∈ O ∧
    ‖linearUnitarizer (bifundamentalDoubletFirstRep.positiveAction k firstRepBasePointAtOne) Φ‖ ≤ K) ∧
  (∀ p ∈ O, ∀ φ, IsSlice p.1 (φ - bifundamentalDoubletFirstRep.infinitesimalAction (linearUnitarizer p.1 p.2 φ) p.2)) ∧
  ∀ k ∈ unitary (SpinGaugeMonoid 2 2), ∀ Ψ Φ φ, linearUnitarizer (bifundamentalDoubletFirstRep.positiveAction k Ψ) (bifundamentalDoubletFirstRep.positiveAction k Φ) (bifundamentalDoubletFirstRep.positiveAction k φ) = InfinitesimalGaugeAlgebra.adjointAction k.2.2 (linearUnitarizer Ψ Φ φ) ∧
    (IsSlice (bifundamentalDoubletFirstRep.positiveAction k Ψ) (bifundamentalDoubletFirstRep.positiveAction k φ) ↔ IsSlice Ψ φ)
def RotationLiftCubeActsTrivially : Prop := ∀ y ∈ positiveClassTypes, ∀ v, fieldSymmetryAction (rotationLift thirdTurnAngle (typeIsotropy y) ^ 3) v = v
def ApproxKernelMassSmallNearAxis : Prop := ∀ (R₁ R₂ : ℝ) (e : ℂ → BoundedPolynomialMap) (h : GaugeAmbientAlgebra 2 2) (z : ℂ → FieldSpace), 2 ≤ R₁ → AdmissiblePerturbation R₁ R₂ (-Real.pi) e →
  (∀ v, fieldSymmetryAction (rotationLift thirdTurnAngle h ^ 3) v = v) →
  IsEquivariantFiniteDefectSolution 1 3 (R₁ ^ (2 / 3 : ℝ)) (polynomialToBranchedFrame e) h z → HasTrivialEquivariantKernel 1 3 (polynomialToBranchedFrame e) h z → ∀ R'' η : ℝ, 0 < η → ∃ J ≥ R'', ∃ θ > 0,
  ∀ (L : DeckLattice) (ρ : ℝ) N (c v : RealFourSpace → FieldSpace) (S : ℝ), J < ρ → IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame N → IsCloseToModel 2 θ J (rhsFromZetaFrame (fibreCutoffPolynomial e)) L branchedCoverMetric.orthonormalFrame N →
  ContDiffOn ℝ ∞ c (tube ρ) → IsDeckEquivariantField L ρ h c → JetNormLeOn (box 4 J) 1 θ (c - pullback z) → ContDiffOn ℝ ∞ v (tube ρ) → IsDeckEquivariantField L ρ h v →
  L.normalizedIntegral 0 J (fun x => ‖v x‖ ^ 2) ≤ S → L.normalizedIntegral 0 J (fun x => ‖deformationOperator branchedCoverMetric.orthonormalFrame N c v x‖ ^ 2) ≤ θ * S →
  L.normalizedIntegral 0 R'' (fun x => ‖v x‖ ^ 2) ≤ η * S
def SliceComponentSmallNearAxis : Prop := ∀ R₁ R₂ e y δ R z, IsNormalizedModelSolution R₁ R₂ e y δ R z → ∀ ε K : ℝ, 0 < ε → ∃ J ≥ R + 6, ∃ θ > 0,
  ∀ (L : DeckLattice) (ρ : ℝ) N (c v : RealFourSpace → FieldSpace) (ξ : RealFourSpace → GaugeAlgebra) (M : ℝ), J + 1 < ρ → IsTubeBackground L ρ branchedCoverMetric.orthonormalFrame N →
  IsCloseToModel 12 θ J (rhsFromZetaFrame (fibreCutoffPolynomial e)) L branchedCoverMetric.orthonormalFrame N → SolvesOn branchedCoverMetric.orthonormalFrame N (tube ρ) c → IsDeckEquivariantField L ρ (typeIsotropy y) c → EqOn c (pullback z) (tube (J + 1)) →
  SolvesOn branchedCoverMetric.orthonormalFrame N (tube ρ) (c + v) → IsDeckEquivariantField L ρ (typeIsotropy y) v → ContDiffOn ℝ ∞ ξ (tube ρ) → IsDeckEquivariantGaugeAlgebra L ρ (typeIsotropy y) ξ →
  (∀ x ∈ tube ρ, balancedGaugeCondition branchedCoverMetric.orthonormalFrame c (v - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame c ξ) x = 0) → (∀ x, threeHalvesRadius x ≤ J → ‖v x‖ ≤ θ) → 0 ≤ M →
  L.normalizedIntegral 0 J (fun x => ‖v x‖ ^ 2) ≤ K * M → L.normalizedIntegral 0 J (fun x => ‖v x - infinitesimalGaugeAction branchedCoverMetric.orthonormalFrame c ξ x‖ ^ 2) ≤ K * M →
  IsBalancedSliceCorrection y R (ε * M) L ρ branchedCoverMetric.orthonormalFrame c v ξ
def GluedSolutionRegular : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∃ θ₀ > 0, ∀ R₁ R₂ e y δ R zU, δ ≤ θ₀ → IsNormalizedModelSolution R₁ R₂ e y δ R zU → ∃ J, ∃ θ > 0,
  ∀ J' ≥ J, ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜), ∀ (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ), ConnectedSpace X → B.deformationPair.index S.metric.frameGeometry = 0 → ∀ lam Xp H c₀ z,
  T.IsGluedSolution n lam Xp θ₀ R J' θ e y zU H c₀ z → S.metric.HasTrivialStabilizer z ∧ S.metric.IsRegular firstRepCouplings (S.pinnedPerturbation n 1 lam + Xp) z
def GluedSolutionUnique : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∃ θ₀ > 0, ∀ R₁ R₂ e y δ R zU, δ ≤ θ₀ → IsNormalizedModelSolution R₁ R₂ e y δ R zU → ∃ J, ∃ θ > 0,
  ∀ J' ≥ J, ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜), ∀ (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ), ConnectedSpace X → ∀ lam Xp H c₀ z, T.IsGluedSolution n lam Xp θ₀ R J' θ e y zU H c₀ z →
  ∀ c, S.metric.IsPerturbedSolution firstRepCouplings 0 (S.pinnedPerturbation n 1 lam + Xp) c → IsUnitaryGaugeOver c₀ c (T.farZone (R - 1)) θ₀ →
  JetNormLeOn (box 4 J') 9 θ (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig c) - pullback zU) → S.metric.IsGaugeEquivalent z c
def RealizationExistsAndSymmetric : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜), ∀ (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ), T.IsAdapted → ∀ R, 1 ≤ R → (∃ H c₀, T.IsRealization baseType R H c₀) ∧
  ∀ y ∈ positiveClassTypes, ∀ H c₀, T.IsRealization y R H c₀ → ∃ H' c₀', T.IsRealization (negLastTwoCoords y) R H' c₀'
def RealizationsGaugeEquivalent : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜), ∀ (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ), SimplyConnectedSpace X → T.IsAdapted → ∀ R, 1 ≤ R → R < ρ → ∀ y ∈ positiveClassTypes,
  ∀ H c₀ H' c₀', T.IsRealization y R H c₀ → T.IsRealization y R H' c₀' → ∃ g, B.IsGaugeTransformation g ∧
    (∀ a, ∀ x ∈ 𝒜.chartTargetOver (T.farZone R) a, (S.metric.applyGauge g c₀).potential a x = c₀'.potential a x ∧ (S.metric.applyGauge g c₀).matterField a x = c₀'.matterField a x) ∧
    ∃ γ ∈ ineffectiveKernel, ∀ x ∈ tube ρ, T.pullbackGauge g x = γ * H' x * star (H x)
def RealizesTypeOfCloseToModel : Prop := ∀ δ₀ n, OrbitTubularNeighborhood δ₀ n → ∃ δ₅ > 0, ∀ R₁ R₂ e y δ R zU, δ ≤ δ₅ → IsNormalizedModelSolution R₁ R₂ e y δ R zU →
  ∀ (k : ℕ) (J θ' : ℝ), R + 2 ≤ J → 0 < θ' → ∃ θ > 0, ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜), ∀ (S : ConformalStructureData B) (Ω : Set X) (L : DeckLattice) (ρ : ℝ) (T : TubeCoveringChart S.metric Ω L ρ), T.IsAdapted → J < ρ → L.mesh ≤ 1 → ∀ c G (δc : ℝ), δc ≤ δ₅ →
  S.metric.IsSmoothConfiguration c → S.IsNearSeedOrbit c (T.farZone (R - 2)) δc → IsDeckGaugeIntertwiner L J screwMotionLift (typeIsotropy y) G →
  JetNormLeOn (box 4 (J - 1)) (k + 1) θ (fieldGaugeTransform branchedCoverMetric.orthonormalFrame G (T.pullbackConfig c) - pullback zU) →
  ∃ H c₀, T.IsRealization y (R - 1) H c₀ ∧ IsUnitaryGaugeOver c₀ c (T.farZone (R - 1)) δc ∧
    JetNormLeOn (box 4 (J - 1)) k θ' (fieldGaugeTransform branchedCoverMetric.orthonormalFrame (fun x => star (H x)) (T.pullbackConfig c) - pullback zU)

end MonopoleEquations
