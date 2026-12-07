import MonopoleEquations.ConnectionsAndCurvature.AssociatedBundleStructure
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
structure CompatibleMetric.IsSmoothConfigurationOn (M : CompatibleMetric B) (Ω : Set X) (c : Configuration 𝒜 r s V) : Prop where
  contDiffOn_potential : ∀ a, ContDiffOn ℝ ∞ (c.potential a) (𝒜.chartTargetOver Ω a)
  contDiffOn_matterField : ∀ a, ContDiffOn ℝ ∞ (c.matterField a) (𝒜.chartTargetOver Ω a)
  eq_transition_on_overlap : ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a,
    c.potential a x = transitionPotential (M.frame a) (𝒜.transition a b) (B.liftedTransition a b) (c.potential b) x ∧
      c.matterField a x = P.positiveAction (B.liftedTransition a b x) (c.matterField b (𝒜.transition a b x))
def CompatibleMetric.IsSolutionOn (M : CompatibleMetric B) (t : GaugeFactor r s → ℝ) (Ω : Set X) (c : Configuration 𝒜 r s V) : Prop :=
  M.IsSmoothConfigurationOn Ω c ∧ ∀ a, P.IsSolutionOn t (M.frame a) (𝒜.chartTargetOver Ω a) 0 (c.potential a) (c.matterField a)
def CompatibleMetric.IsGaugeEquivalentOn (M : CompatibleMetric B) (Ω : Set X) (c c' : Configuration 𝒜 r s V) : Prop :=
  ∃ g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s), (∀ a, ContDiffOn ℝ ∞ (g a) (𝒜.chartTargetOver Ω a)) ∧
    (∀ a, ∀ x ∈ 𝒜.chartTargetOver Ω a, g a x ∈ unitary (GaugeAmbientAlgebra r s)) ∧
    (∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a,
      g a x * SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x = SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x * g b (𝒜.transition a b x)) ∧
    ∀ a, ∀ x ∈ 𝒜.chartTargetOver Ω a, c'.potential a x = (M.applyGauge g c).potential a x ∧ c'.matterField a x = (M.applyGauge g c).matterField a x
end

def LocalNotionsUnivIffAndRestrict : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X]
    {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (t : GaugeFactor r s → ℝ) (c c' : Configuration 𝒜 r s V),
  (M.IsSmoothConfigurationOn Set.univ c ↔ M.IsSmoothConfiguration c) ∧ (M.IsSolutionOn t Set.univ c ↔ M.IsSolution t 0 c) ∧
  (M.IsGaugeEquivalentOn Set.univ c c' ↔ M.IsGaugeEquivalent c c') ∧
  ∀ Ω Ω', Ω' ⊆ Ω → (M.IsSmoothConfigurationOn Ω c → M.IsSmoothConfigurationOn Ω' c) ∧
    (M.IsSolutionOn t Ω c → M.IsSolutionOn t Ω' c) ∧ (M.IsGaugeEquivalentOn Ω c c' → M.IsGaugeEquivalentOn Ω' c c')

def PullbackExistsUnique : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X]
    {X' : Type} [TopologicalSpace X'] [ChartedSpace RealFourSpace X'] [T2Space X'] [CompactSpace X']
    [IsManifold (𝓡 4) ∞ X']
    {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {M : CompatibleMetric B}
    {𝒜' : FiniteAtlas X'} {B' : LiftedPrincipalBundle P 𝒜'} {M' : CompatibleMetric B'}
    {f : X → X'} {Ω : Set X} {h : Fin 𝒜.numCharts → Fin 𝒜'.numCharts → RealFourSpace → SpinGaugeMonoid r s} {Ω' : Set X'},
  P.IsQuaternionicUnitary → IsometricBundleMap M M' f Ω h → IsOpen Ω' → Set.MapsTo f Ω Ω' → ∀ c', M'.IsSmoothConfigurationOn Ω' c' →
    (∃ c, IsPullback M 𝒜' f Ω h c c') ∧ ∀ c, IsPullback M 𝒜' f Ω h c c' → M.IsSmoothConfigurationOn Ω c ∧
      ∀ c₂, IsPullback M 𝒜' f Ω h c₂ c' → ∀ a, ∀ x ∈ 𝒜.chartTargetOver Ω a, c₂.potential a x = c.potential a x ∧ c₂.matterField a x = c.matterField a x

def PullbackPreservesSolutionsAndInvariants : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X]
    {X' : Type} [TopologicalSpace X'] [ChartedSpace RealFourSpace X'] [T2Space X'] [CompactSpace X']
    [IsManifold (𝓡 4) ∞ X']
    {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} {M : CompatibleMetric B}
    {𝒜' : FiniteAtlas X'} {B' : LiftedPrincipalBundle P 𝒜'} {M' : CompatibleMetric B'}
    {f : X → X'} {Ω : Set X} {h : Fin 𝒜.numCharts → Fin 𝒜'.numCharts → RealFourSpace → SpinGaugeMonoid r s} {Ω' : Set X'}
    {c : Configuration 𝒜 r s V} {c' : Configuration 𝒜' r s V},
  P.IsQuaternionicUnitary → IsometricBundleMap M M' f Ω h → IsOpen Ω' → Set.MapsTo f Ω Ω' → M'.IsSmoothConfigurationOn Ω' c' →
  IsPullback M 𝒜' f Ω h c c' →
    (∀ t, M'.IsSolutionOn t Ω' c' → M.IsSolutionOn t Ω c) ∧
    (∀ d d', M'.IsSmoothConfigurationOn Ω' d' → IsPullback M 𝒜' f Ω h d d' → M'.IsGaugeEquivalentOn Ω' c' d' →
      M.IsGaugeEquivalentOn Ω c d) ∧
    ∀ a b, ∀ x ∈ 𝒜.mapOverlap 𝒜' f Ω a b,
      (M.frame a).scalarCurvature x = (M'.frame b).scalarCurvature (𝒜.mapInCoords 𝒜' f a b x) ∧
      (∀ φ, topologicalChargeDensity φ (fieldStrength (M.frame a) (c.potential a) x) =
        topologicalChargeDensity φ (fieldStrength (M'.frame b) (c'.potential b) (𝒜.mapInCoords 𝒜' f a b x))) ∧
      (∀ k, ‖iteratedCovariantDerivTensor (M.frame a) (P.positiveSpinorConnection (M.frame a) (c.potential a)) k (c.matterField a) x‖ =
        ‖iteratedCovariantDerivTensor (M'.frame b) (P.positiveSpinorConnection (M'.frame b) (c'.potential b)) k (c'.matterField b) (𝒜.mapInCoords 𝒜' f a b x)‖) ∧
      ∀ k, ‖iteratedCovariantDerivTensor (M.frame a) (((adjointConnection (c.potential a)).cotangentTensor (M.frame a)).cotangentTensor (M.frame a)) k (fieldStrength (M.frame a) (c.potential a)) x‖ =
        ‖iteratedCovariantDerivTensor (M'.frame b) (((adjointConnection (c'.potential b)).cotangentTensor (M'.frame b)).cotangentTensor (M'.frame b)) k (fieldStrength (M'.frame b) (c'.potential b))
          (𝒜.mapInCoords 𝒜' f a b x)‖

end MonopoleEquations
