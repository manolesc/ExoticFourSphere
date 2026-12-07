import MonopoleEquations.GaugeRepresentations.MomentMapPenaltyStatements
import MonopoleEquations.ConnectionsAndCurvature.TwistedConnectionCutoffEstimates
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations

def conjImagISign (p : ℍ) : ℝ := conjImMatrix p 0 0
def QuaternionicRepresentation.weightedPerpMomentMapNormSq {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V)
    (t : GaugeFactor r s → ℝ) (v : V) : ℝ :=
  ∑ α : GaugeAlgebraBasisIndex r s, t α.factor * P.momentMap v 1 α ^ 2 + ∑ α : GaugeAlgebraBasisIndex r s, t α.factor * P.momentMap v 2 α ^ 2

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

structure LiftedPrincipalBundle.IsOddBoundedSmooth (B : LiftedPrincipalBundle P 𝒜) (Ω : Set X) (U : 𝒜.LocalFamily ℝ) : Prop where
  contDiffOn : ∀ a, ContDiffOn ℝ ∞ (U a) (𝒜.chartTargetOver Ω a)
  eq_conjImagISign_mul_transition : ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a, U a x = conjImagISign (B.liftedTransition a b x).1 * U b (𝒜.transition a b x)
  abs_le_one : ∀ a, ∀ x ∈ 𝒜.chartTargetOver Ω a, |U a x| ≤ 1
def CompatibleMetric.cutoffPhaseTransitionDensity (M : CompatibleMetric B) (ζ : X → ℝ) (U : 𝒜.LocalFamily ℝ) : 𝒜.LocalFamily ℝ := fun a x =>
  𝒜.localize ζ a x ^ 2 * (‖covariantDeriv (M.frame a) (0 : Connection ℝ) (U a) x‖ + (1 - U a x ^ 2))
def CompatibleMetric.HasPhaseTransitionCost [MeasurableSpace X] (M : CompatibleMetric B) (Ω : Set X) (ζ : X → ℝ) (lam : ℝ) : Prop :=
  ∀ U, B.IsOddBoundedSmooth Ω U → lam ≤ M.frameGeometry.integral (M.cutoffPhaseTransitionDensity ζ U)

structure CompatibleMetric.NearlyComplexCutoffData [MeasurableSpace X] (M : CompatibleMetric B) (Ω : Set X) (ζ f : X → ℝ) (C β ε ℓ : ℝ) : Prop where
  isOpen : IsOpen Ω
  normalizesImagIOn : B.NormalizesImagIOn Ω
  contMDiff_cutoff : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ζ
  contMDiff_conformalFactor : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f
  cutoff_mem_Icc : ∀ p, 0 ≤ ζ p ∧ ζ p ≤ 1
  tsupport_cutoff_subset : tsupport ζ ⊆ Ω
  abs_conformalFactor_le : ∀ p, |f p| ≤ C
  norm_covariantDeriv_cutoff_le : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖covariantDeriv (M.frame a) (0 : Connection ℝ) (𝒜.localize ζ a) x‖ ≤ C
  tolerance_mem_Icc : 0 ≤ ε ∧ ε ≤ 1
  connectionForm_and_twistCurvature_le : ∀ a, ∀ x ∈ 𝒜.chartTargetOver (tsupport ζ) a, ‖(M.frame a).connectionFormJKPart x‖ ≤ ε ∧ M.twistCurvatureComponentZero (1 / 4) f a x ≤ 1 + ε
  volume_univ_le : (M.frameGeometry.frameVolumeMeasure univ).toReal ≤ C
  volume_cutoff_ne_one_le : (M.frameGeometry.frameVolumeMeasure {p | ζ p ≠ 1}).toReal ≤ β
  integral_cutoff_sq_le : ∫ p, ζ p ^ 2 ∂M.frameGeometry.frameVolumeMeasure ≤ 8 * Real.pi ^ 2 * ℓ + β
def CompatibleMetric.IsConformalRescaling (M M' : CompatibleMetric B) (f : X → ℝ) : Prop :=
  ∀ a, ∀ x ∈ 𝒜.chartTarget a, M'.frame a x = Real.exp (𝒜.localize f a x / 2) • M.frame a x
def CompatibleMetric.IsConformallyRescaledSolution (M : CompatibleMetric B) (t : GaugeFactor r s → ℝ) (f : X → ℝ) (u : Configuration 𝒜 r s V) : Prop :=
  M.IsSmoothConfiguration u ∧ ∀ a, P.IsConformallyRescaledSolutionOn t (𝒜.localize f a) (M.frame a) (𝒜.chartTarget a) (u.potential a) (u.matterField a)
end

def ConformalSolutionTransfer : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M M' : CompatibleMetric B) {f : X → ℝ} {t : GaugeFactor r s → ℝ} {c : Configuration 𝒜 r s V},
    P.IsQuaternionicUnitary → ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f → M.IsConformalRescaling M' f → M'.IsSolution t 0 c →
  ∃ u : Configuration 𝒜 r s V, M.IsConformallyRescaledSolution t f u ∧ (∀ φ, M.topologicalCharge φ u.potential = M'.topologicalCharge φ c.potential) ∧
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, u.matterField a x = Real.exp (-(𝒜.localize f a x / 2)) • c.matterField a x

def TopologicalChargeLeMomentMapIntegral : Prop := ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (φ₀ : GaugeFactor r s) (S : ℝ), P.IsQuaternionicUnitary → ∃ C' : ℝ, 0 < C' ∧
  ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
    {ζ f : X → ℝ} {β : ℝ} {t : GaugeFactor r s → ℝ} {u : Configuration 𝒜 r s V}, Continuous ζ → (∀ p, 0 ≤ ζ p ∧ ζ p ≤ 1) →
    (M.frameGeometry.frameVolumeMeasure {p | ζ p ≠ 1}).toReal ≤ β → (∀ φ, 0 ≤ t φ) → t φ₀ = 1 / 2 → M.IsConformallyRescaledSolution t f u →
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖u.matterField a x‖ ≤ S) →
  16 * Real.pi ^ 2 * M.topologicalCharge φ₀ u.potential ≤
    M.frameGeometry.integral (fun a x => 𝒜.localize ζ a x ^ 2 * P.weightedMomentMapNormSq t (u.matterField a x)) + C' * β

def CompatibleMetric.energyBudgetDensity {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
    (M : CompatibleMetric B) (t : GaugeFactor r s → ℝ) (Λ : ℝ) (ζ f : X → ℝ) (u : Configuration 𝒜 r s V) : 𝒜.LocalFamily ℝ := fun a x =>
  𝒜.localize ζ a x ^ 2 * (‖M.twistedCovariantDeriv (1 / 4) f u a x‖ ^ 2 / 2 - 2 * ‖u.matterField a x‖ ^ 2 + P.weightedMomentMapNormSq t (u.matterField a x) +
    Λ * P.weightedPerpMomentMapNormSq t (u.matterField a x))

def EnergyBudgetBound : Prop := ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (φ₀ : GaugeFactor r s) (C S Λ : ℝ), P.IsQuaternionicUnitary → 0 ≤ Λ →
    ∃ C' : ℝ, 0 < C' ∧
  ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B)
    {Ω : Set X} {ζ f : X → ℝ} {β ε ℓ : ℝ} {t : GaugeFactor r s → ℝ} {u : Configuration 𝒜 r s V},
    M.NearlyComplexCutoffData Ω ζ f C β ε ℓ → (∀ φ, 0 ≤ t φ) → t φ₀ = 1 / 2 → M.IsConformallyRescaledSolution t f u →
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖u.matterField a x‖ ≤ S) →
  𝒜.IsContinuous (M.energyBudgetDensity t Λ ζ f u) ∧
  16 * Real.pi ^ 2 * M.topologicalCharge φ₀ u.potential + M.frameGeometry.integral (M.energyBudgetDensity t Λ ζ f u) ≤ C' * (β + ε)

def ChargeLtOfQuarticMomentMapBound : Prop := ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (φ₀ : GaugeFactor r s) (C v : ℝ), P.IsQuaternionicUnitary → 0 < C → 0 < v →
    ∃ η : ℝ, 0 < η ∧
  ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M M' : CompatibleMetric B)
    {Ω : Set X} {ζ f : X → ℝ} {β ε ℓ : ℝ} {t : GaugeFactor r s → ℝ} {c : Configuration 𝒜 r s V},
    M.NearlyComplexCutoffData Ω ζ f C β ε ℓ → M.IsConformalRescaling M' f → (∀ a, ∀ x ∈ 𝒜.chartTarget a, -C ≤ (M'.frame a).scalarCurvature x) →
    β + ε ≤ η → 1 / C ≤ ℓ → (∀ φ, 0 ≤ t φ) → t φ₀ = 1 / 2 → (∀ w, v * ‖w‖ ^ 4 ≤ P.weightedMomentMapNormSq t w) →
    M'.IsSolution t 0 c → (∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖c.matterField a x‖ ^ 4 ≤ P.weightedMomentMapNormSq t (c.matterField a x)) →
    M'.topologicalCharge φ₀ c.potential < ℓ

def QuarticMomentMapBoundOnStratum : Prop := ∀ t : GaugeFactor 2 2 → ℝ, 1 ≤ t (.inl 0) → 1 / 2 ≤ t (.inl 1) → 1 ≤ t (.inr 0) →
  0 ≤ t (.inr 1) → ∀ v : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2), (∀ b, v (.inr b) = 0) →
  ‖v‖ ^ 4 ≤ bifundamentalDoubletFirstRep.weightedMomentMapNormSq t v ∧ ‖v‖ ^ 4 ≤ bifundamentalDoubletSecondRep.weightedMomentMapNormSq t v

def QuarticCrossInvariantGradBound : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : Frame) (A : GaugePotential 2 2) (θ : RealFourSpace → RealFourSpace)
    (Ψ : RealFourSpace → QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (x : RealFourSpace), DifferentiableAt ℝ Ψ x →
  ‖covariantDeriv e (0 : Connection ℝ) (fun y => quarticCrossInvariant (Ψ y)) x‖ ≤
    C * ‖Ψ x‖ ^ 3 * ‖covariantDeriv e (bifundamentalDoubletSecondRep.twistedConnection e A θ) Ψ x‖

def ExistsSmoothOddTruncation : Prop := ∀ k : ℝ, 0 < k → ∃ (h : ℝ → ℝ) (K : ℝ), 0 ≤ K ∧ ContDiff ℝ ∞ h ∧
  (∀ y, h (-y) = -h y) ∧ (∀ y, |h y| ≤ 1) ∧ (∀ y, |deriv h y| ≤ K) ∧
  ∀ y, k ≤ |y| → h y ^ 2 = 1 ∧ deriv h y = 0

def TruncationCompIsOddFunction : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletSecondRep 𝒜} {Ω : Set X} {Φ : 𝒜.LocalFamily (QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2))}
    {h : ℝ → ℝ}, B.NormalizesImagIOn Ω → B.positiveActionCocycle.IsSmoothSection Φ → ContDiff ℝ ∞ h → (∀ y, h (-y) = -h y) →
    (∀ y, |h y| ≤ 1) → B.IsOddBoundedSmooth Ω fun a x => h (quarticCrossInvariant (Φ a x))

def OddFunctionDensityContinuous : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {Ω : Set X} {ζ : X → ℝ} {U : 𝒜.LocalFamily ℝ},
    IsOpen Ω → B.NormalizesImagIOn Ω → Continuous ζ → tsupport ζ ⊆ Ω → B.IsOddBoundedSmooth Ω U →
  𝒜.IsContinuous (M.cutoffPhaseTransitionDensity ζ U) ∧ (∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 ≤ M.cutoffPhaseTransitionDensity ζ U a x) ∧
    ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a, (conjImagISign (B.liftedTransition a b x).1 = 1 ∨ conjImagISign (B.liftedTransition a b x).1 = -1) ∧
      ∀ᶠ y in 𝓝 x, conjImagISign (B.liftedTransition a b y).1 = conjImagISign (B.liftedTransition a b x).1

def BifundamentalSolutionLevelBound : Prop := ∀ C : ℝ, 0 < C → ∃ η : ℝ, 0 < η ∧ ∀ lam : ℝ, 0 < lam → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
  ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle bifundamentalDoubletSecondRep 𝒜}
    (M M' : CompatibleMetric B) {Ω : Set X} {ζ f : X → ℝ} {β ε ℓ : ℝ} {t : GaugeFactor 2 2 → ℝ}
    {c : Configuration 𝒜 2 2 (QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2))},
    M.NearlyComplexCutoffData Ω ζ f C β ε ℓ → M.HasPhaseTransitionCost Ω ζ lam → M.IsConformalRescaling M' f →
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, -C ≤ (M'.frame a).scalarCurvature x) → β + ε ≤ η * lam →
    t (.inl 1) = 1 / 2 → T₀ ≤ t (.inl 0) → T₀ ≤ t (.inr 0) → T₀ ≤ t (.inr 1) →
    M'.IsSolution t 0 c → M'.topologicalCharge (.inl 1) c.potential < ℓ

end MonopoleEquations
