import MonopoleEquations.ConnectionsAndCurvature.ConformalChangeAndConstantCurvature
import MonopoleEquations.ConnectionsAndCurvature.LocalConfigurationsAndPullback
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

def quaternionNegInv (y : RealFourSpace) : RealFourSpace := ofQuaternion (-(toQuaternion y)⁻¹)

structure InversionChartPair (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] where
  chart : Fin 2 → OpenPartialHomeomorph X RealFourSpace
  chart_mem_maximalAtlas : ∀ a, chart a ∈ IsManifold.maximalAtlas (𝓡 4) ∞ X
  exists_mem_chart_source : ∀ p, ∃ a, p ∈ (chart a).source
  chart_target_eq_univ : ∀ a, (chart a).target = Set.univ
  symm_mem_source_iff_ne_zero : ∀ a b, a ≠ b → ∀ y, (chart a).symm y ∈ (chart b).source ↔ y ≠ 0
  transition_eq_quaternionNegInv : ∀ a b, a ≠ b → ∀ y, y ≠ 0 → chart b ((chart a).symm y) = quaternionNegInv y

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ}
def InversionChartPair.toFiniteAtlas (T : InversionChartPair X) : FiniteAtlas X := ⟨2, T.chart, T.chart_mem_maximalAtlas, T.exists_mem_chart_source⟩
def clutchingCocycle (g : RealFourSpace → GaugeAmbientAlgebra r s) : Fin 2 → Fin 2 → RealFourSpace → SpinGaugeMonoid r s :=
  ![![fun _ => 1, fun y => (‖y‖⁻¹ • toQuaternion y, ‖y‖⁻¹ • star (toQuaternion y), g y)],
    ![fun y => (-(‖y‖⁻¹ • toQuaternion y), -(‖y‖⁻¹ • star (toQuaternion y)), star (g (quaternionNegInv y))), fun _ => 1]]
def IsClutchingMap (g : RealFourSpace → GaugeAmbientAlgebra r s) : Prop :=
  ContDiffOn ℝ ∞ g {0}ᶜ ∧ ∀ y, y ≠ 0 → g y ∈ unitary (GaugeAmbientAlgebra r s)

def SphereHasInversionCharts : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X],
  Nonempty (X ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin (4 + 1))) 1) →
    Nonempty (InversionChartPair X)

def ClutchedBundleHasRoundMetric : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V) (T : InversionChartPair X)
    (g : RealFourSpace → GaugeAmbientAlgebra r s), P.IsQuaternionicUnitary → IsClutchingMap g →
  (∀ a, T.toFiniteAtlas.chartTarget a = Set.univ) ∧ (∀ a b, a ≠ b → T.toFiniteAtlas.overlap a b = {0}ᶜ) ∧ ConnectedSpace X ∧
  ∃ B : LiftedPrincipalBundle P T.toFiniteAtlas, B.liftedTransition = clutchingCocycle g ∧ B.HasCocycleDefectIn {1} ∧ ∃ M : CompatibleMetric B, ∀ a, M.frame a = Frame.stereographicSphere

def MetricJoinedToAnyMetric : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 𝒜' : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (G' : OrthonormalFrameMetric 𝒜'),
  ∃ N : ℝ → CompatibleMetric B, CompatibleMetric.IsSmoothFamily N ∧ (∀ τ, τ ≤ 0 → ∀ a, Set.EqOn ((N τ).frame a) (M.frame a) (𝒜.chartTarget a)) ∧
    (∀ τ, 1 ≤ τ → N τ = N 1) ∧ (N 1).frameGeometry.metricInner = G'.metricInner

def MetricJoinedToUnitCurvature : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B), P.IsQuaternionicUnitary →
  Nonempty (InversionChartPair X) → ∃ N : ℝ → CompatibleMetric B, CompatibleMetric.IsSmoothFamily N ∧
    (∀ τ, τ ≤ 0 → ∀ a, Set.EqOn ((N τ).frame a) (M.frame a) (𝒜.chartTarget a)) ∧ (∀ τ, 1 ≤ τ → N τ = N 1) ∧
    ∀ a, ((N 1).frame a).HasConstSectionalCurvature (𝒜.chartTarget a) 1

structure OrthonormalFrameMetric.IsClosedTwoForm {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) (f : 𝒜.LocalFamily (CotangentTensor (CotangentTensor ℝ))) : Prop where
  isSmoothSection : (((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).cotangentTensor G).IsSmoothSection f
  antisymm : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i j, f a x j i = -f a x i j
  cyclic_sum_covariantDeriv_eq_zero : ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i j k,
    covariantDeriv (G.frame a) ((Connection.cotangentTensor 0 (G.frame a)).cotangentTensor (G.frame a)) (f a) x i j k +
    covariantDeriv (G.frame a) ((Connection.cotangentTensor 0 (G.frame a)).cotangentTensor (G.frame a)) (f a) x j k i +
    covariantDeriv (G.frame a) ((Connection.cotangentTensor 0 (G.frame a)).cotangentTensor (G.frame a)) (f a) x k i j = 0

def ExactnessIndependentOfMetric : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] {𝒜 𝒜' : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) (G' : OrthonormalFrameMetric 𝒜'),
  (∀ f, G.IsClosedTwoForm f → ∃ f', G'.IsClosedTwoForm f' ∧ ∀ α', ((TransitionCocycle.trivial 𝒜' ℝ).cotangentTensor G').IsSmoothSection α' →
    (∀ b, ∀ y ∈ 𝒜'.chartTarget b, antisymmetrize ℝ (covariantDeriv (G'.frame b) (Connection.cotangentTensor 0 (G'.frame b)) (α' b) y) = f' b y) →
    ∃ α, ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).IsSmoothSection α ∧
      ∀ a, ∀ x ∈ 𝒜.chartTarget a, antisymmetrize ℝ (covariantDeriv (G.frame a) (Connection.cotangentTensor 0 (G.frame a)) (α a) x) = f a x) ∧
  ∀ α, ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).IsSmoothSection α →
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, antisymmetrize ℝ (covariantDeriv (G.frame a) (Connection.cotangentTensor 0 (G.frame a)) (α a) x) = 0) →
    ∃ α', ((TransitionCocycle.trivial 𝒜' ℝ).cotangentTensor G').IsSmoothSection α' ∧
      (∀ b, ∀ y ∈ 𝒜'.chartTarget b, antisymmetrize ℝ (covariantDeriv (G'.frame b) (Connection.cotangentTensor 0 (G'.frame b)) (α' b) y) = 0) ∧
      ∀ u : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u →
        (∀ b, ∀ y ∈ 𝒜'.chartTarget b, covariantDeriv (G'.frame b) 0 (𝒜'.localize u b) y = α' b y) →
        ∀ a, ∀ x ∈ 𝒜.chartTarget a, covariantDeriv (G.frame a) 0 (𝒜.localize u a) x = α a x

def SphereClosedFormsExact : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜), Nonempty (InversionChartPair X) →
  (∀ f, G.IsClosedTwoForm f → ∃ α, ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).IsSmoothSection α ∧
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, antisymmetrize ℝ (covariantDeriv (G.frame a) (Connection.cotangentTensor 0 (G.frame a)) (α a) x) = f a x) ∧
  ∀ α, ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor G).IsSmoothSection α →
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, antisymmetrize ℝ (covariantDeriv (G.frame a) (Connection.cotangentTensor 0 (G.frame a)) (α a) x) = 0) →
    ∃ u : X → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u ∧
      ∀ a, ∀ x ∈ 𝒜.chartTarget a, covariantDeriv (G.frame a) 0 (𝒜.localize u a) x = α a x

def ExactFormSelfDualIntegralEq : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (α : 𝒜.LocalFamily RealFourSpace), P.IsQuaternionicUnitary →
  ((TransitionCocycle.trivial 𝒜 ℝ).cotangentTensor M.frameGeometry).IsSmoothSection α →
  M.frameGeometry.integral (fun a x => ‖selfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (α a) x))‖ ^ 2) =
    M.frameGeometry.integral fun a x => ‖antiSelfDualComponents ℝ (antisymmetrize ℝ (covariantDeriv (M.frame a) (Connection.cotangentTensor 0 (M.frame a)) (α a) x))‖ ^ 2

def ParallelSectionProperties : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [ConnectedSpace X] {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W)
    (Γ : Fin 𝒜.numCharts → Connection W), κ.IsOrthogonalCocycle → κ.IsMetricConnection G Γ →
  (∀ f : 𝒜.LocalFamily W, 𝒜.IsCompatible f → 𝒜.IsSmooth f → (∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i, (G.frame a).directionalDeriv i (f a) x = 0) →
    ∃ c, ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = c) ∧
  ∀ u, κ.IsSmoothSection u → (∀ a, ∀ x ∈ 𝒜.chartTarget a, covariantDeriv (G.frame a) (Γ a) (u a) x = 0) →
    (∃ c, ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖u a x‖ = c) ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ i j, curvature (G.frame a) (Γ a) x i j (u a x) = 0

def SphereStabilizerStructure : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {A : Fin 𝒜.numCharts → GaugePotential r s}, P.IsQuaternionicUnitary → Nonempty (InversionChartPair X) →
    M.IsConnection A →
  (∀ b : Fin s, M.topologicalCharge (.inr b) A = 0) ∧
  (∀ ξ, B.adjointCocycle.IsSmoothSection ξ → (∀ a, ∀ x ∈ 𝒜.chartTarget a, covariantDeriv (M.frame a) (adjointConnection (A a)) (ξ a) x = 0) →
    (∀ f : Fin r, M.topologicalCharge (.inl f) A ≠ 0 → ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ m, ξ a x (.inl (f, m)) = 0) ∧
    ∀ b : Fin s, ∃ c, ∀ a, ∀ x ∈ 𝒜.chartTarget a, ξ a x (.inr b) = c) ∧
  ∀ g, B.IsGaugeTransformation g → (∀ a, ∀ x ∈ 𝒜.chartTarget a, gaugeTransform (M.frame a) (g a) (A a) x = A a x) →
    (∀ f : Fin r, M.topologicalCharge (.inl f) A ≠ 0) →
    ∃ z ∈ unitary (GaugeAmbientAlgebra r s), (∀ f, z.1 f = 1 ∨ z.1 f = -1) ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a, g a x = z

def MomentMapNonzeroOfPosCharge : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {t : GaugeFactor r s → ℝ} {c : Configuration 𝒜 r s V}, P.IsQuaternionicUnitary →
    M.IsSolution t 0 c → ∀ f, 0 < M.topologicalCharge f c.potential →
  ∃ a, ∃ x ∈ 𝒜.chartTarget a, ∃ m α, GaugeAlgebraBasisIndex.factor α = f ∧ P.momentMap (c.matterField a x) m α ≠ 0

end MonopoleEquations
