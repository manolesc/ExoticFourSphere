import MonopoleEquations.PhaseTransitionEnergy.SignReversingLineFamily
import MonopoleEquations.APrioriEstimates.ExoticSmoothStructureComparisonPath
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations

structure CompatibleMetric.HasUniformBounds {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
    (M : CompatibleMetric B) (f : X → ℝ) (C : ℝ) : Prop where
  abs_le : ∀ p, |f p| ≤ C
  abs_curvatureTensor_le : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i j k l, |(M.frame a).curvatureTensor x i j k l| ≤ C
  norm_covariantDeriv_le : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize f a) x‖ ≤ C
  abs_traceSecondCovariantDeriv_le : ∀ a, ∀ x ∈ 𝒜.chartTarget a, |divCovariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize f a) x| ≤ C

def UniformBoundsOfChartBounds : Prop := ∀ C : ℝ, ∃ C' : ℝ, 0 < C' ∧ ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
    [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation 2 2 RepresentationSpace} {B : LiftedPrincipalBundle P 𝒜}
    (S : ConformalStructureData B) {Ω : Set X}, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ S.conformalFactor →
    (∀ p, ∃ Q : IsometricBallChart S.metric.frameGeometry Ω p, S.ChartBounded Q C) → S.metric.HasUniformBounds S.conformalFactor C'

def ScalarCurvatureBoundedOfConformalRescaling : Prop := ∀ C : ℝ, ∃ C' : ℝ, 0 < C' ∧ ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
    [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M M' : CompatibleMetric B) {f : X → ℝ},
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f → M.HasUniformBounds f C → M.IsConformalRescaling M' f →
  ∀ a, ∀ x ∈ 𝒜.chartTarget a, |(M'.frame a).scalarCurvature x| ≤ C'

def Frame.selfDualConnectionPotential (e : Frame) : GaugePotential 2 2 := fun x =>
  WithLp.toLp 2 fun i => InfinitesimalGaugeAlgebra.ofGaugeAlgebra (![e.selfDualConnectionForm x i, e.selfDualConnectionForm x i], 0)

def Frame.reducedPotentialDifference (e : Frame) (θ : RealFourSpace → RealFourSpace) : GaugePotential 2 2 := fun x =>
  WithLp.toLp 2 fun i => InfinitesimalGaugeAlgebra.ofGaugeAlgebra (![θ x i • imaginaryUnits 0 - e.connectionFormJKPart x i, θ x i • imaginaryUnits 0 - e.connectionFormJKPart x i], 0)

def InterpolatedPotentialLocalDensity : Prop := ∀ C : ℝ, ∃ C' : ℝ, 0 < C' ∧ ∀ {e : Frame} {U : Set RealFourSpace} {f ζ : RealFourSpace → ℝ} {ε : ℝ},
    e.IsSmoothOn U → ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ ζ U → 0 ≤ ε → ε ≤ 1 → ∀ x ∈ U,
    (∀ i j k l, |e.curvatureTensor x i j k l| ≤ C) → ‖covariantDeriv e (0 : Connection ℝ) f x‖ ≤ C → ‖covariantDeriv e (0 : Connection ℝ) ζ x‖ ≤ C →
    0 ≤ ζ x → ζ x ≤ 1 → (e.IsApproxParallelComplexStructureAt f ε x ∨ ζ =ᶠ[𝓝 x] 0) →
  let F := fieldStrength e (fun y => e.selfDualConnectionPotential y + ζ y • e.reducedPotentialDifference (e.scaledComplexGradient (1 / 4) f) y) x
  (∀ b, topologicalChargeDensity (.inr b) F = 0) ∧ topologicalChargeDensity (.inl 0) F = topologicalChargeDensity (.inl 1) F ∧ ∀ j, |topologicalChargeDensity (.inl j) F| ≤ C' ∧
    (ζ x = 1 → covariantDeriv e (0 : Connection ℝ) ζ x = 0 → |topologicalChargeDensity (.inl j) F - 1| ≤ 3 * ε)

def InterpolatedPotentialIsConnection : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation 2 2 RepresentationSpace} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {Ω : Set X}
    {ζ f : X → ℝ}, P.IsQuaternionicUnitary → B.HasDiagonalTransitions → IsOpen Ω → B.NormalizesImagIOn Ω → ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ζ →
    tsupport ζ ⊆ Ω → ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f →
  M.IsConnection fun a y => (M.frame a).selfDualConnectionPotential y +
    𝒜.localize ζ a y • (M.frame a).reducedPotentialDifference ((M.frame a).scaledComplexGradient (1 / 4) (𝒜.localize f a)) y

def TopologicalChargeApproxCutoffVolume : Prop := ∀ C : ℝ, ∃ C' : ℝ, 0 < C' ∧ ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X]
    [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
    {P : QuaternionicRepresentation 2 2 RepresentationSpace} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {Ω : Set X} {ζ f : X → ℝ} {ε v : ℝ},
    P.IsQuaternionicUnitary → B.HasDiagonalTransitions → IsOpen Ω → B.NormalizesImagIOn Ω → ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ζ →
    (∀ p, 0 ≤ ζ p ∧ ζ p ≤ 1) → tsupport ζ ⊆ Ω → ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f → M.HasUniformBounds f C →
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ≤ C) → 0 ≤ ε → ε ≤ 1 →
    (∀ a, ∀ x ∈ 𝒜.chartTargetOver (tsupport ζ) a, (M.frame a).IsApproxParallelComplexStructureAt (𝒜.localize f a) ε x) →
    (M.frameGeometry.frameVolumeMeasure univ).toReal ≤ C → (M.frameGeometry.frameVolumeMeasure {p | ζ p ≠ 1}).toReal ≤ v → ∀ A, M.IsConnection A →
  (∀ b, M.topologicalCharge (.inr b) A = 0) ∧ M.topologicalCharge (.inl 0) A = M.topologicalCharge (.inl 1) A ∧
    |8 * Real.pi ^ 2 * M.topologicalCharge (.inl 1) A - ∫ p, ζ p ^ 2 ∂M.frameGeometry.frameVolumeMeasure| ≤ C' * (v + ε)

def FirstRepSolutionChargeBound : Prop := ∀ C : ℝ, 0 < C → ∃ η : ℝ, 0 < η ∧
  ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
    (M M' : CompatibleMetric B) {Ω : Set X} {ζ f : X → ℝ} {β ε ℓ : ℝ} {c : Configuration 𝒜 2 2 RepresentationSpace},
    M.NearlyComplexCutoffData Ω ζ f C β ε ℓ → M.IsConformalRescaling M' f → (∀ a, ∀ x ∈ 𝒜.chartTarget a, -C ≤ (M'.frame a).scalarCurvature x) →
    β + ε ≤ η → M'.IsSolution firstRepCouplings 0 c →
  M'.topologicalCharge (.inl 0) c.potential + 2 * M'.topologicalCharge (.inl 1) c.potential + M'.topologicalCharge (.inr 0) c.potential +
    M'.topologicalCharge (.inr 1) c.potential / 3 < 3 * ℓ + 1 / 3

def ExistsComparisonPathOfPhaseTransitionCost : Prop := ∀ C : ℝ, 0 < C → ∃ η : ℝ, 0 < η ∧ ∀ lam : ℝ, 0 < lam → lam ≤ 1 →
  ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B₁ : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
    (M M' : CompatibleMetric B₁) {Ω : Set X} {ζ f : X → ℝ} {β ε ℓ : ℝ},
    𝒜.HasConvexCharts → B₁.HasDiagonalTransitions → B₁.HasCocycleDefectIn {1, diagonalGaugeElement (-1) (-1)} → M.NearlyComplexCutoffData Ω ζ f C β ε ℓ → M.HasPhaseTransitionCost Ω ζ lam →
    M.IsConformalRescaling M' f → (∀ a, ∀ x ∈ 𝒜.chartTarget a, -C ≤ (M'.frame a).scalarCurvature x) → β + ε ≤ η * lam → 1 / C ≤ ℓ →
    (∀ A, M'.IsConnection A → (∀ j, ℓ ≤ M'.topologicalCharge (.inl j) A) ∧ ∀ b, 0 ≤ M'.topologicalCharge (.inr b) A) →
  ∃ (B₂ : LiftedPrincipalBundle bifundamentalDoubletSecondRep 𝒜) (M₂ : ℝ → CompatibleMetric B₂) (c₁ c₂ : ℝ → GaugeFactor 2 2 → ℝ),
    IsComparisonPath B₁ B₂ (fun _ => M') M₂ c₁ c₂ ∧ c₁ 1 = firstRepCouplings

def ExistsComparisonPathOfQuantitativeControl : Prop := ∀ (K₀ K : Set RealFourSpace) (C₀ C : ℝ), IsCompact K₀ → IsCompact K → K₀ ⊆ K → 0 < C₀ →
    SignApproximationOn K₀ K C₀ → 0 < C → ∃ η : ℝ, 0 < η ∧
  ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B₁ : LiftedPrincipalBundle bifundamentalDoubletFirstRep 𝒜}
    (S : ConformalStructureData B₁) (M' : CompatibleMetric B₁) {Ω : Set X} {ζ : X → ℝ} {R W ε v l : ℝ},
    𝒜.HasConvexCharts → S.QuantitativeControl Ω univ ζ C R W ε v → B₁.HasCocycleDefectIn {1, diagonalGaugeElement (-1) (-1)} → 0 ≤ ε →
    1 / C ≤ (S.metric.frameGeometry.frameVolumeMeasure univ).toReal → 0 < l → l ≤ 1 → ε + v ≤ η * l →
    Nonempty (S.metric.SignReversingLineFamily Ω ζ K₀ K C l) → S.metric.IsConformalRescaling M' S.conformalFactor →
  ∃ (B₂ : LiftedPrincipalBundle bifundamentalDoubletSecondRep 𝒜) (M₂ : ℝ → CompatibleMetric B₂) (c₁ c₂ : ℝ → GaugeFactor 2 2 → ℝ),
    IsComparisonPath B₁ B₂ (fun _ => M') M₂ c₁ c₂ ∧ c₁ 1 = firstRepCouplings

end MonopoleEquations
