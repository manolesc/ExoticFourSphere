import MonopoleEquations.ConnectionsAndCurvature.SpinCoverLiftAndCocycles
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

def LineSubbundleHasUnitSection : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X} {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] (κ : TransitionCocycle 𝒜 W) (π : 𝒜.LocalFamily (W →L[ℝ] W)),
    Nonempty (InversionChartPair X) → κ.IsOrthogonalCocycle → 𝒜.IsSmooth π →
    (∀ a b, ∀ x ∈ 𝒜.overlap a b, π a x ∘L κ a b x = κ a b x ∘L π b (𝒜.transition a b x)) →
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, ∃ v : W, ‖v‖ = 1 ∧ ∀ w, π a x w = ⟪v, w⟫ • v) →
  ∃ ξ, κ.IsSmoothSection ξ ∧ ∀ a, ∀ x ∈ 𝒜.chartTarget a, ‖ξ a x‖ = 1 ∧ ∀ w, π a x w = ⟪ξ a x, w⟫ • ξ a x

def ParallelProjectionTrivialOnNonzeroLevel : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {A : Fin 𝒜.numCharts → GaugePotential r s}, P.IsQuaternionicUnitary → Nonempty (InversionChartPair X) →
    M.IsConnection A → ∀ π : 𝒜.LocalFamily (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s),
  (∀ a b, ∀ x ∈ 𝒜.overlap a b, π a x ∘L B.adjointCocycle a b x = B.adjointCocycle a b x ∘L π b (𝒜.transition a b x)) →
  (∀ a, IsParallel (M.frame a) (𝒜.chartTarget a) (adjointConnection (A a)) (adjointConnection (A a)) (π a)) →
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, π a x * π a x = π a x ∧ (∀ ξ η, ⟪π a x ξ, η⟫ = ⟪ξ, π a x η⟫) ∧
    ∀ c, π a x * InfinitesimalGaugeAlgebra.couplingScale c = InfinitesimalGaugeAlgebra.couplingScale c * π a x) →
  ∀ f : Fin r, M.topologicalCharge (.inl f) A ≠ 0 →
    (∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ m, π a x (InfinitesimalGaugeAlgebra.basisVector (.inl (f, m))) = 0) ∨
      ∀ a, ∀ x ∈ 𝒜.chartTarget a, ∀ m, π a x (InfinitesimalGaugeAlgebra.basisVector (.inl (f, m))) = InfinitesimalGaugeAlgebra.basisVector (.inl (f, m))

structure MomentMapNeZeroAndCentralTrivial : Prop where
  exists_momentMap_ne_zero_of_topologicalCharge_pos : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V}
    {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) {t : GaugeFactor r s → ℝ} {η} {c : Configuration 𝒜 r s V}, P.IsQuaternionicUnitary →
    M.IsSolution t η c → (∀ a x, ∀ g ∈ unitary (GaugeAmbientAlgebra r s), selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) (η a x) = η a x) →
    ∀ f : Fin r, 0 < M.topologicalCharge (.inl f) c.potential →
    ∃ a, ∃ x ∈ 𝒜.chartTarget a, ∃ i m, P.momentMap (c.matterField a x) i (.inl (f, m)) ≠ 0
  ker_of_central_fixes_blocks : ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {P : QuaternionicRepresentation r s V} {n : ℕ} {π : Fin n → V →L[ℝ] V} {v : Fin n → V},
    P.IsQuaternionicUnitary → (∀ β g, π β * P.groupAction g = P.groupAction g * π β) → (∀ β, π β * π β = π β) → ∑ β, π β = 1 →
    (∀ β (N : Submodule ℝ V), (∀ v ∈ N, π β v = v ∧ (∀ a, P.quaternionMul a v ∈ N) ∧ ∀ ξ, P.infinitesimalAction ξ v ∈ N) →
      N = ⊥ ∨ ∀ v, π β v ∈ N) → (∀ β a, π β * P.quaternionMul a = P.quaternionMul a * π β) → (∀ β, π β (v β) ≠ 0) →
    (∀ z ∈ unitary (GaugeAmbientAlgebra r s), (∀ f, z.1 f = 1 ∨ z.1 f = -1) → (∀ β, P.groupAction z (v β) = v β) →
      P.IsIneffectiveCentral (1, 1, z)) ∧
    ({g ∈ unitary (GaugeAmbientAlgebra r s) | P.groupAction g = 1}.Finite → ∀ ξ : InfinitesimalGaugeAlgebra r s, (∀ f m, ξ (.inl (f, m)) = 0) →
      (∀ β, P.infinitesimalAction ξ (v β) = 0) → ξ = 0)

end MonopoleEquations
