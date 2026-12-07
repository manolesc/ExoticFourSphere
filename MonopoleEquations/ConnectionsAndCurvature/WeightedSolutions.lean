import MonopoleEquations.ConnectionsAndCurvature.TopologicalChargeStatements
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

def BlockWeightedExtension.sqrtWeightOperator {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (E : BlockWeightedExtension V)
    (n : Fin E.numBlocks → ℝ) : V →L[ℝ] V := ∑ β, √(E.blockWeight n β) • E.blockProjection β

def WeightedSolutionRescalesToUnweighted : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
  [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X},
  ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V},
  ∀ {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (E : BlockWeightedExtension V), P.IsQuaternionicUnitary →
  P.IrreducibleDecomposition E.numBlocks E.blockProjection → (∀ n β, 0 ≤ E.blockWeight n β) →
  (∀ β β', β ≠ β' → E.blockProjection β * E.blockProjection β' = 0) ∧
  (∀ n τ v, P.scaledMomentMap τ (E.weightOperator n v) v = P.scaledMomentMap τ (E.sqrtWeightOperator n v) (E.sqrtWeightOperator n v) ∧
    ⟪E.weightOperator n v, v⟫ = ‖E.sqrtWeightOperator n v‖ ^ 2 ∧
    P.scaledMomentMap τ (E.weightOperator n v) v = ∑ β, E.blockWeight n β • P.scaledMomentMap τ (E.blockProjection β v) (E.blockProjection β v)) ∧
  (∀ β u, B.positiveActionCocycle.IsSmoothSection u → B.positiveActionCocycle.IsSmoothSection (fun a x => E.blockProjection β (u a x)) ∧
    ∀ (A : Fin 𝒜.numCharts → GaugePotential r s) a, ∀ x ∈ 𝒜.chartTarget a,
    P.chiralOperator (M.frame a) (A a) (fun y => E.blockProjection β (u a y)) x = E.blockProjection β (P.chiralOperator (M.frame a) (A a) (u a) x)) ∧
  (∀ τ η c, E.IsSolution M τ η c → M.IsSolution τ η ⟨c.potential, fun a x => E.sqrtWeightOperator (E.blockSqNorms M c) (c.matterField a x)⟩) ∧
  (∀ τ η c, M.IsSmoothConfiguration c → (∀ a, ∀ x ∈ 𝒜.chartTarget a, P.chiralOperator (M.frame a) (c.potential a) (c.matterField a) x = 0) →
    E.constraint (E.blockSqNorms M c) = 0 → M.IsSolution τ η ⟨c.potential, fun a x => E.sqrtWeightOperator (E.blockSqNorms M c) (c.matterField a x)⟩ →
    E.IsSolution M τ η c) ∧
  ∀ τ η c, (BlockWeightedExtension.unweighted E.blockProjection).IsSolution M τ η c ↔ M.IsSolution τ η c

def WeightedSolutionGenericOnSphere : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
  [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X},
  ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V},
  ∀ {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (E : BlockWeightedExtension V) {t η} {c : Configuration 𝒜 r s V},
  P.IsQuaternionicUnitary → Nonempty (InversionChartPair X) → P.IrreducibleDecomposition E.numBlocks E.blockProjection →
  {g ∈ unitary (GaugeAmbientAlgebra r s) | P.groupAction g = 1}.Finite → E.IsSolution M t η c →
  (∀ a x, ∀ g ∈ unitary (GaugeAmbientAlgebra r s), selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) (η a x) = η a x) →
  (∀ f : Fin r, 0 < M.topologicalCharge (.inl f) c.potential) → (∀ β, ∃ a, ∃ x ∈ 𝒜.chartTarget a, E.blockProjection β (c.matterField a x) ≠ 0) →
  M.IsGeneric E.blockProjection c

def PosScalarWeightedSolutionChargeNonpos : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
  [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X},
  ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V},
  ∀ {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (E : BlockWeightedExtension V) {t : GaugeFactor r s → ℝ}
  {c : Configuration 𝒜 r s V}, P.IsQuaternionicUnitary → P.IrreducibleDecomposition E.numBlocks E.blockProjection → (∀ n β, 0 ≤ E.blockWeight n β) → (∀ φ, 0 ≤ t φ) →
  (∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 < (M.frame a).scalarCurvature x) → E.IsSolution M t 0 c → ∀ f, M.topologicalCharge f c.potential ≤ 0

end MonopoleEquations
