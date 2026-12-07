import MonopoleEquations.ConnectionsAndCurvature.InversionChartsAndClutching
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory
noncomputable section
namespace MonopoleEquations

def LinearODEWellPosed : Prop := ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    {U : Set RealFourSpace} {L : ℝ × RealFourSpace → (A →L[ℝ] A)}, IsOpen U →
    ContDiffOn ℝ ∞ L (Set.univ ×ˢ U) → ∀ s₀ : RealFourSpace → A, ContDiffOn ℝ ∞ s₀ U →
  (∃ s : ℝ × RealFourSpace → A, ContDiffOn ℝ ∞ s (Set.Ioo (-1 : ℝ) 2 ×ˢ U) ∧ (∀ x ∈ U, s (0, x) = s₀ x) ∧
    ∀ x ∈ U, ∀ τ ∈ Set.Ioo (-1 : ℝ) 2, HasDerivAt (fun τ => s (τ, x)) (L (τ, x) (s (τ, x))) τ) ∧
  ∀ x ∈ U, ∀ w : ℝ → A, w 0 = 0 → (∀ τ ∈ Set.Ioo (-1 : ℝ) 2, HasDerivAt w (L (τ, x) (w τ)) τ) →
    ∀ τ ∈ Set.Ioo (-1 : ℝ) 2, w τ = 0

def UnitaryCocycleIsCoboundary : Prop := ∀ {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [StarModule ℝ R]
    [FiniteDimensional ℝ R] {ι : Type} [Fintype ι] {Ω : Set RealFourSpace} {z : RealFourSpace} {V : ι → Set RealFourSpace}
    {k : ι → ι → RealFourSpace → R}, IsOpen Ω → StarConvex ℝ z Ω → (∀ a, IsOpen (V a)) → (∀ a, V a ⊆ Ω) →
    (∀ y ∈ Ω, ∃ a, y ∈ V a) → (∀ a b, ContDiffOn ℝ ∞ (k a b) (V a ∩ V b)) →
    (∀ a b, ∀ y ∈ V a ∩ V b, k a b y ∈ unitary R) →
    (∀ a b c, ∀ y ∈ V a ∩ V b ∩ V c, k a b y * k b c y = k a c y) →
  ∃ h : ι → RealFourSpace → R, (∀ a, ContDiffOn ℝ ∞ (h a) (V a)) ∧ (∀ a, ∀ y ∈ V a, h a y ∈ unitary R) ∧
    ∀ a b, ∀ y ∈ V a ∩ V b, k a b y * h b y = h a y

structure SpinCoverLiftProperties : Prop where
  exists_local_sections : ∃ (N : Fin 4 → Set (RealFourSpace →L[ℝ] RealFourSpace)) (p q : Fin 4 → (RealFourSpace →L[ℝ] RealFourSpace) → ℍ),
    (∀ j, IsOpen (N j) ∧ ContDiffOn ℝ ∞ (p j) (N j) ∧ ContDiffOn ℝ ∞ (q j) (N j)) ∧
    ∀ O : RealFourSpace →L[ℝ] RealFourSpace, (∀ v, ‖O v‖ = ‖v‖) → 0 < O.det → (∃ j, O ∈ N j) ∧
      ∀ j, O ∈ N j → ‖p j O‖ = 1 ∧ ‖q j O‖ = 1 ∧ leftRightMulCLM (p j O) (q j O) = O
  exists_lift_of_starConvex : ∀ {Ω : Set RealFourSpace} {z : RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)}, IsOpen Ω → StarConvex ℝ z Ω →
    ContDiffOn ℝ ∞ O Ω → (∀ y ∈ Ω, (∀ v, ‖O y v‖ = ‖v‖) ∧ 0 < (O y).det) →
    ∃ p q : RealFourSpace → ℍ, ContDiffOn ℝ ∞ p Ω ∧ ContDiffOn ℝ ∞ q Ω ∧
      ∀ y ∈ Ω, ‖p y‖ = 1 ∧ ‖q y‖ = 1 ∧ leftRightMulCLM (p y) (q y) = O y

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {r s : ℕ} {V : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
def CompatibleMetric.IsPositivelyOrientedIn (M : CompatibleMetric B) (𝒜' : FiniteAtlas X) : Prop := ∀ a b, ∀ x ∈ 𝒜.mapOverlap 𝒜' id Set.univ a b,
  0 < (fderiv ℝ (𝒜.mapInCoords 𝒜' id a b) x ∘L M.frame a x).det
end

def ExistsStarChartTrivialization : Prop := ∀ {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] {r s : ℕ} {V : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {P : QuaternionicRepresentation r s V} {𝒜 𝒜' : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜} (M : CompatibleMetric B) (G' : OrthonormalFrameMetric 𝒜')
    (b : Fin 𝒜'.numCharts) (z : RealFourSpace), P.IsQuaternionicUnitary → B.HasCocycleDefectIn {1} → StarConvex ℝ z (𝒜'.chartTarget b) → G'.metricInner = M.frameGeometry.metricInner →
    M.IsPositivelyOrientedIn 𝒜' → (∀ y ∈ 𝒜'.chartTarget b, 0 < (G'.frame b y).det) →
  ∃ h : Fin 𝒜.numCharts → RealFourSpace → SpinGaugeMonoid r s,
    (∀ a, IsTransition (M.frame a) (𝒜.mapOverlap 𝒜' id Set.univ a b) (G'.frame b) (𝒜'.chartTarget b) (𝒜.mapInCoords 𝒜' id a b) (h a)) ∧
    ∀ a a', ∀ x ∈ 𝒜.overlap a a' ∩ 𝒜.mapOverlap 𝒜' id Set.univ a b, B.liftedTransition a a' x * h a' (𝒜.transition a a' x) = h a x

end MonopoleEquations
