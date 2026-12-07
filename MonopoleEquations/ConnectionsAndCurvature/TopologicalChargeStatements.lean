import MonopoleEquations.ConnectionsAndCurvature.SubrepresentationRestriction
import MonopoleEquations.BubblingCompactness.TopologicalChargeIntegrality
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

def ExistsConnectionVanishingNearFinset : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X},
  ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V},
  ∀ {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (S : Finset X), P.IsQuaternionicUnitary →
  ∃ (ρ : ℝ) (A : Fin 𝒜.numCharts → GaugePotential r s), 0 < ρ ∧ M.IsConnection A ∧
    (∀ p ∈ S, Metric.closedBall (𝒜.chart (𝒜.chartIndex p) p) (2 * ρ) ⊆ 𝒜.chartTarget (𝒜.chartIndex p) ∧
      ∀ x ∈ Metric.closedBall (𝒜.chart (𝒜.chartIndex p) p) (2 * ρ), A (𝒜.chartIndex p) x = 0) ∧
    ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint
      ((𝒜.chart (𝒜.chartIndex p)).symm '' Metric.closedBall (𝒜.chart (𝒜.chartIndex p) p) (2 * ρ))
      ((𝒜.chart (𝒜.chartIndex q)).symm '' Metric.closedBall (𝒜.chart (𝒜.chartIndex q) q) (2 * ρ))

def TopologicalChargeDiffIsInteger : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X},
  ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V},
  ∀ {B B' : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (h : GaugeEquivalentOffFinite B B'), P.IsQuaternionicUnitary →
  ∀ f, ∃ n : ℤ, (f.isRight → n = 0) ∧ ∀ A A', M.IsConnection A → (M.ofSameSpinTransitions h.1).IsConnection A' →
    (M.ofSameSpinTransitions h.1).topologicalCharge f A' = M.topologicalCharge f A + n

def SphereVolumeEq : Prop := (∫ y, Frame.stereographicSphere.volumeDensity y = 8 * Real.pi ^ 2 / 3) ∧
  ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (T : InversionChartPair X) (G : OrthonormalFrameMetric T.toFiniteAtlas),
    (∀ a, G.frame a = Frame.stereographicSphere) → G.integral (fun _ _ => 1) = 8 * Real.pi ^ 2 / 3

def SpinorBundleChargeEqOne : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X},
  ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V},
  ∀ {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (f : Fin r), P.IsQuaternionicUnitary →
  (∀ a b, ∀ x ∈ 𝒜.overlap a b, (B.liftedTransition a b x).2.2.1 f = (B.liftedTransition a b x).1) →
  (∃ A, M.IsConnection A ∧ ∀ a x i m, A a x i (.inl (f, m)) = imCoords ((M.frame a).selfDualConnectionForm x i) m) ∧
  (∀ A, M.IsConnection A → 32 * Real.pi ^ 2 * M.topologicalCharge (.inl f) A = M.frameGeometry.integral fun a x =>
    ∑ i, ∑ j, ((M.frame a).curvatureSelfDualBlock x i j ^ 2 - (M.frame a).curvatureMixedBlock x i j ^ 2)) ∧
  (Nonempty (InversionChartPair X) → ∀ A, M.IsConnection A → M.topologicalCharge (.inl f) A = 1)

def ExistsSmoothFamilyConcat : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X},
  ∀ {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {P : QuaternionicRepresentation r s V},
  ∀ {B : LiftedPrincipalBundle P 𝒜} (N N' : ℝ → CompatibleMetric B), CompatibleMetric.IsSmoothFamily N →
  CompatibleMetric.IsSmoothFamily N' → 𝒜.EqOnTargets (N 1).frame (N' 0).frame → ∃ (L : ℝ → CompatibleMetric B) (β : ℝ → ℝ), CompatibleMetric.IsSmoothFamily L ∧
    ContDiff ℝ ∞ β ∧ (∀ τ, β τ ∈ Set.Icc (0 : ℝ) 2) ∧ (∀ τ, τ ≤ 0 → β τ = 0) ∧ (∀ τ, 1 ≤ τ → β τ = 2) ∧
    Monotone β ∧ (∀ τ ∈ Set.Icc (1 / 3 : ℝ) (2 / 3), β τ = 1) ∧
    (∀ τ, τ ≤ 1 / 2 → L τ = N (β τ)) ∧ ∀ τ, 1 / 2 < τ → L τ = N' (β τ - 1)

end MonopoleEquations
