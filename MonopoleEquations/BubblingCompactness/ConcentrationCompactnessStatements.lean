import MonopoleEquations.BubblingCompactness.JetDensityInequalities
import MonopoleEquations.ConnectionsAndCurvature.LocalConfigurationsAndPullback
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

def concentrationSet {ι : Type} (l : Filter ι) (u : ι → RealFourSpace → ℝ) (U : Set RealFourSpace) : Set RealFourSpace :=
  {x ∈ U | ∃ ε > 0, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in l, ε < ∫ y in ball x ρ, u n y}

structure JetDensityFamily {ι : Type} (C : ℕ → ℝ → ℝ) (l : Filter ι) (e : ι → Frame) (j : ι → ℕ → RealFourSpace → ℝ)
    (U : Set RealFourSpace) (e' : Frame) : Prop where
  limitFrame_isSmoothOn : e'.IsSmoothOn U
  frame_tendstoSmoothLocally : TendstoSmoothLocally l U e e'
  locally_jetDensityInequalities_energy_bounded : ∀ x ∈ U, ∃ ρ > 0, (∀ N, ∃ κ, ∀ᶠ n in l, JetDensityInequalities C N (e n) (ball x ρ) κ (j n)) ∧
    ∃ E : ℝ, ∀ᶠ n in l, IntegrableOn (j n 0) (ball x ρ) ∧ (∫ y in ball x ρ, j n 0 y) ≤ E

def ConcentrationSetLocallyFinite : Prop := ∀ (ι : Type) (l : Ultrafilter ι) (C : ℕ → ℝ → ℝ) (e : ι → Frame)
  (j : ι → ℕ → RealFourSpace → ℝ) (U : Set RealFourSpace) (e' : Frame), JetDensityFamily C l e j U e' →
  (∀ x ∈ U, ∃ ρ > 0, ball x ρ ⊆ U ∧ ball x ρ ∩ concentrationSet l (fun n => j n 0) U ⊆ {x}) ∧
  (∀ K ⊆ U, IsCompact K → ∃ ε > 0, ∀ x ∈ K ∩ concentrationSet l (fun n => j n 0) U,
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ n in (l : Filter ι), ε < ∫ y in ball x ρ, j n 0 y) ∧
  ∀ x ∈ U \ concentrationSet l (fun n => j n 0) U, ∃ ρ > 0, ∀ k, ∃ M, ∀ᶠ n in (l : Filter ι),
    ∀ y ∈ ball x ρ, j n k y ≤ M

def JetBoundedNearIsolatedPoint : Prop := ∀ (ι : Type) (l : Ultrafilter ι) (C : ℕ → ℝ → ℝ) (e : ι → Frame)
  (j : ι → ℕ → RealFourSpace → ℝ) (j' : ℕ → RealFourSpace → ℝ) (z : RealFourSpace) (R : ℝ) (e' : Frame) (ε₁ C₁ θ : ℝ),
  0 < R → 0 < ε₁ → 0 < θ → JetDensityFamily C l e j (ball z R) e' →
  (∀ k, TendstoSmoothLocally (l : Filter ι) (ball z R \ {z}) (fun n => j n k) (j' k)) →
  (∃ ρ > 0, ∀ᶠ n in (l : Filter ι), ∀ a b, 0 < a → b ≤ ρ → (∫ y in annulus z a b, j n 0 y) ≤ ε₁ →
    HoleFillingInequality (j n 0) z a b C₁ θ) →
  ∀ R' < R, ∀ k, ∃ M, ∀ y ∈ ball z R' \ {z}, ∀ᶠ n in (l : Filter ι), j n k y ≤ M

def JetNormSqLimitExists : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι)
  (D : ι → LocalConfiguration r s V) (U : Set RealFourSpace) (e' : Frame), e'.IsSmoothOn U → EventuallySmoothLocally l D U →
  TendstoSmoothLocally (l : Filter ι) U (fun n => (D n).frame) e' → EventuallyJetBoundedLocally P l D U →
  ∃ j' : ℕ → RealFourSpace → ℝ, ∀ k, TendstoSmoothLocally (l : Filter ι) U (fun n => (D n).jetNormSq P k) (j' k)

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}

def CompatibleMetric.localConfiguration (M : CompatibleMetric B) (c : Configuration 𝒜 r s V) (a : Fin 𝒜.numCharts) : LocalConfiguration r s V := ⟨𝒜.chartTarget a, M.frame a, c.potential a, c.matterField a⟩

structure GlobalCompactnessHypotheses (l : Filter ι) (M : ι → CompatibleMetric B) (M' : CompatibleMetric B) (c : ι → Configuration 𝒜 r s V) (S : Set X) :
    Prop where
  finite_singularSet : S.Finite
  frame_tendstoSmoothLocally : ∀ a, TendstoSmoothLocally l (𝒜.chartTarget a) (fun n => (M n).frame a) (M'.frame a)
  eventually_isSmoothConfiguration : ∀ᶠ n in l, (M n).IsSmoothConfiguration (c n)
  jetBounded_off_singularSet : ∀ a, EventuallyJetBoundedLocally P l (fun n => (M n).localConfiguration (c n) a) (𝒜.chartTargetOver Sᶜ a)
  boundedEnergyOnBall_near_singularPoint : ∀ p ∈ S, ∃ a, p ∈ (𝒜.chart a).source ∧ ∃ R > 0, ball (𝒜.chart a p) R ⊆ 𝒜.chartTarget a ∧
    (∀ d, ∃ t, ∀ y ∈ ball (𝒜.chart a p) R \ {𝒜.chart a p}, ∀ᶠ n in l, ((M n).localConfiguration (c n) a).FieldJetBound P d y t) ∧
    ∃ κ E, BoundedEnergyOnBall l (fun n => (M n).localConfiguration (c n) a) (𝒜.chart a p) R (M'.frame a) κ E

structure GaugeLimitOnRefinedAtlas (l : Filter ι) (M : ι → CompatibleMetric B) (M' : CompatibleMetric B) (c : ι → Configuration 𝒜 r s V) (S : Set X)
    (𝒜' : FiniteAtlas X) (τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts) (g : Fin 𝒜'.numCharts → ι → RealFourSpace → GaugeAmbientAlgebra r s) (c' : Configuration 𝒜' r s V) :
    Prop where
  globalCompactnessHypotheses : GlobalCompactnessHypotheses l M M' c S
  refines : 𝒜'.Refines 𝒜 τ
  chart_eq_of_mem_singularSet : ∀ p ∈ S, ∀ j j', p ∈ (𝒜'.chart j).source → p ∈ (𝒜'.chart j').source → j = j'
  isSmooth_potential : 𝒜'.IsSmooth c'.potential
  isSmooth_matterField : 𝒜'.IsSmooth c'.matterField
  convergesAfterGauge : ∀ j, ConvergesAfterGauge P l (fun n => (M n).localConfiguration (c n) (τ j)) (g j)
    ⟨𝒜'.chartTargetOver Sᶜ j, M'.frame (τ j), c'.potential j, c'.matterField j⟩
  chart_eq_ball_of_mem_singularSet : ∀ p ∈ S, ∀ j, p ∈ (𝒜'.chart j).source → (∀ p' ∈ S, p' ∈ (𝒜'.chart j).source → p' = p) ∧
    ∃ R κ E, 𝒜'.chartTarget j = ball (𝒜'.chart j p) R ∧
      BoundedEnergyOnBall l (fun n => (M n).localConfiguration (c n) (τ j)) (𝒜'.chart j p) R (M'.frame (τ j)) κ E

structure IsLimitBundle (M' : CompatibleMetric B) {𝒜' : FiniteAtlas X} (τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts) (B' : LiftedPrincipalBundle P 𝒜')
    (c' : Configuration 𝒜' r s V) : Prop where
  liftedTransition_spinParts_eq : ∀ j m x, (B'.liftedTransition j m x).1 = (B.liftedTransition (τ j) (τ m) x).1 ∧ (B'.liftedTransition j m x).2.1 = (B.liftedTransition (τ j) (τ m) x).2.1
  hasCocycleDefectIn_of_hasCocycleDefectIn : ∀ K, B.HasCocycleDefectIn K → B'.HasCocycleDefectIn K
  exists_compatibleMetric_frame_eq : ∀ M₀ : CompatibleMetric B, ∃ M₁ : CompatibleMetric B', ∀ j, M₁.frame j = M₀.frame (τ j)
  isSmoothConfiguration_of_frame_eq : ∀ M₁ : CompatibleMetric B', (∀ j, M₁.frame j = M'.frame (τ j)) → M₁.IsSmoothConfiguration c'

structure IsGaugeLimitAwayFrom (l : Filter ι) (M : ι → CompatibleMetric B) (M' : CompatibleMetric B) (c : ι → Configuration 𝒜 r s V) (S : Set X)
    (𝒜' : FiniteAtlas X) (τ : Fin 𝒜'.numCharts → Fin 𝒜.numCharts) (B' : LiftedPrincipalBundle P 𝒜') (u : Fin 𝒜'.numCharts → ι → RealFourSpace → GaugeAmbientAlgebra r s)
    (c' : Configuration 𝒜' r s V) (Ω : ι → Set X) : Prop where
  local_limits : GaugeLimitOnRefinedAtlas l M M' c S 𝒜' τ u c'
  isLimitBundle : IsLimitBundle M' τ B' c'
  isOpen_and_subset_compl : ∀ n, IsOpen (Ω n) ∧ Ω n ⊆ Sᶜ
  exists_nhds_eventually_subset : ∀ p ∉ S, ∃ N ∈ 𝓝 p, ∀ᶠ n in l, N ⊆ Ω n
  unitary_on : ∀ n j, IsSmoothUnitaryOn (u j n) (𝒜'.chartTargetOver (Ω n) j)
  gauge_mul_transition_eq : ∀ n j m, ∀ x ∈ 𝒜'.overlap j m ∩ 𝒜'.chartTargetOver (Ω n) j,
    u j n x * SpinGaugeMonoid.gaugePart (B.liftedTransition (τ j) (τ m)) x = SpinGaugeMonoid.gaugePart (B'.liftedTransition j m) x * u m n (𝒜'.transition j m x)
end

def ForallGlobalSetting (Z : ∀ (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] (r s : ℕ)
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V) (𝒜 : FiniteAtlas X)
    (B : LiftedPrincipalBundle P 𝒜) (ι : Type), Ultrafilter ι → (ι → CompatibleMetric B) → CompatibleMetric B → (ι → Configuration 𝒜 r s V) → Prop) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (r s : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V)
    (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle P 𝒜) (ι : Type) (l : Ultrafilter ι) (M : ι → CompatibleMetric B) (M' : CompatibleMetric B)
    (c : ι → Configuration 𝒜 r s V), P.IsQuaternionicUnitary → Z X r s V P 𝒜 B ι l M M' c

def LocalLimitCoverExists : Prop := ForallGlobalSetting fun X _ _ _ _ _ _ _ _ _ _ _ ι l M M' c => ∀ S : Set X,
  GlobalCompactnessHypotheses (l : Filter ι) M M' c S → ∃ 𝒜' τ g c', GaugeLimitOnRefinedAtlas (l : Filter ι) M M' c S 𝒜' τ g c'

def LimitBundleExists : Prop := ForallGlobalSetting fun X _ _ _ _ _ _ _ _ P _ B ι l M M' c => ∀ (S : Set X) 𝒜' τ g c',
  GaugeLimitOnRefinedAtlas (l : Filter ι) M M' c S 𝒜' τ g c' → ∃ B' : LiftedPrincipalBundle P 𝒜', IsLimitBundle M' τ B' c' ∧
    ∀ j m, TendstoSmoothLocally (l : Filter ι) (𝒜'.overlap j m ∩ 𝒜'.chartTargetOver Sᶜ j)
      (fun n x => g j n x * SpinGaugeMonoid.gaugePart (B.liftedTransition (τ j) (τ m)) x * star (g m n (𝒜'.transition j m x))) (SpinGaugeMonoid.gaugePart (B'.liftedTransition j m))

def GlobalGaugeLimitExists : Prop := ForallGlobalSetting fun X _ _ _ _ _ _ _ _ _ _ _ ι l M M' c => ∀ S : Set X,
  GlobalCompactnessHypotheses (l : Filter ι) M M' c S →
  ∃ 𝒜' τ B' u c' Ω, IsGaugeLimitAwayFrom (l : Filter ι) M M' c S 𝒜' τ B' u c' Ω

def GlobalConvergenceWithoutBubbling : Prop := ForallGlobalSetting fun _ _ _ _ r s V _ _ P 𝒜 B ι l M M' c =>
  ∀ 𝒜' τ B' u c' Ω, IsGaugeLimitAwayFrom (l : Filter ι) M M' c ∅ 𝒜' τ B' u c' Ω →
  ∃ (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (c₀ : Configuration 𝒜 r s V), (∀ n, B.IsGaugeTransformation (g n)) ∧ M'.IsSmoothConfiguration c₀ ∧
    ∀ a, ConvergesAfterGauge P l (fun n => (M n).localConfiguration (c n) a) (fun n => g n a) (M'.localConfiguration c₀ a)

end MonopoleEquations
