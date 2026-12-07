import MonopoleEquations.BubblingCompactness.RemovableSingularityAndBubbling
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

section
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type}
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

structure HasSameSpinAndCocycleDefect (B B' : LiftedPrincipalBundle P 𝒜) : Prop where
  spin_eq : ∀ a b, ∀ x ∈ 𝒜.overlap a b, (B'.liftedTransition a b x).1 = (B.liftedTransition a b x).1 ∧ (B'.liftedTransition a b x).2.1 = (B.liftedTransition a b x).2.1
  cocycleDefect_eq : ∀ a b c, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.overlap a c,
    B'.liftedTransition a b x * B'.liftedTransition b c (𝒜.transition a b x) * star (B'.liftedTransition a c x) =
      B.liftedTransition a b x * B.liftedTransition b c (𝒜.transition a b x) * star (B.liftedTransition a c x)

structure IsIsoOver (B B' : LiftedPrincipalBundle P 𝒜) (Ω : Set X) (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) : Prop where
  isSmoothUnitaryOn : ∀ a, IsSmoothUnitaryOn (g a) (𝒜.chartTargetOver Ω a)
  intertwines_transition : ∀ a b, ∀ x ∈ 𝒜.overlap a b ∩ 𝒜.chartTargetOver Ω a,
    g a x * SpinGaugeMonoid.gaugePart (B.liftedTransition a b) x = SpinGaugeMonoid.gaugePart (B'.liftedTransition a b) x * g b (𝒜.transition a b x)

structure ConvergentFrameFamily (l : Filter ι) {B : LiftedPrincipalBundle P 𝒜} (M' : CompatibleMetric B) {Bn : ι → LiftedPrincipalBundle P 𝒜} (M : ∀ n, CompatibleMetric (Bn n))
    (c : ι → Configuration 𝒜 r s V) : Prop where
  tendsto_frame : ∀ a, TendstoSmoothLocally l (𝒜.chartTarget a) (fun n => (M n).frame a) (M'.frame a)
  eventually_sameSpin_isSmoothConfiguration : ∀ᶠ n in l, HasSameSpinAndCocycleDefect B (Bn n) ∧ (M n).IsSmoothConfiguration (c n)

structure ConvergesChartwiseOff (l : Filter ι) {B : LiftedPrincipalBundle P 𝒜} (M' : CompatibleMetric B) {Bn : ι → LiftedPrincipalBundle P 𝒜}
    (M : ∀ n, CompatibleMetric (Bn n)) (c : ι → Configuration 𝒜 r s V) (S : Set X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s))
    (c' : Configuration 𝒜 r s V) : Prop where
  convergentFrameFamily : ConvergentFrameFamily l M' M c
  finite_singularSet : S.Finite
  isSmooth_potential : 𝒜.IsSmooth c'.potential
  isSmooth_matterField : 𝒜.IsSmooth c'.matterField
  convergesAfterGauge : ∀ a, ConvergesAfterGauge P l (fun n => (M n).localConfiguration (c n) a) (fun n => g n a)
    ⟨𝒜.chartTargetOver Sᶜ a, M'.frame a, c'.potential a, c'.matterField a⟩

def TendstoTransitionAfterGauge (l : Filter ι) (Bn : ι → LiftedPrincipalBundle P 𝒜) (B' : LiftedPrincipalBundle P 𝒜) (S : Set X)
    (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) : Prop :=
  ∀ a b, TendstoSmoothLocally l (𝒜.overlap a b ∩ 𝒜.chartTargetOver Sᶜ a)
    (fun n x => g n a x * SpinGaugeMonoid.gaugePart ((Bn n).liftedTransition a b) x * star (g n b (𝒜.transition a b x))) (SpinGaugeMonoid.gaugePart (B'.liftedTransition a b))
end

def ForallSequencesOfBundles (Z : ∀ (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [MeasurableSpace X] (r s : ℕ)
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (P : QuaternionicRepresentation r s V) (𝒜 : FiniteAtlas X)
    (B : LiftedPrincipalBundle P 𝒜) (ι : Type) (_ : Ultrafilter ι) (_ : CompatibleMetric B) (Bn : ι → LiftedPrincipalBundle P 𝒜),
    (∀ n, CompatibleMetric (Bn n)) → (ι → Configuration 𝒜 r s V) → Prop) : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (r s : ℕ) (V : Type)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V)
    (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle P 𝒜) (ι : Type) (l : Ultrafilter ι) (M' : CompatibleMetric B) (Bn : ι → LiftedPrincipalBundle P 𝒜)
    (M : ∀ n, CompatibleMetric (Bn n)) (c : ι → Configuration 𝒜 r s V), P.IsQuaternionicUnitary → Z X r s V P 𝒜 B ι l M' Bn M c

def IsoOverProperties : Prop := ∀ (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
    [IsManifold (𝓡 4) ∞ X] (r s : ℕ) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (𝒜 : FiniteAtlas X) (B₁ B₂ B₃ : LiftedPrincipalBundle P 𝒜), P.IsQuaternionicUnitary →
  HasSameSpinAndCocycleDefect B₁ B₁ ∧ (HasSameSpinAndCocycleDefect B₁ B₂ → HasSameSpinAndCocycleDefect B₂ B₁) ∧ (HasSameSpinAndCocycleDefect B₁ B₂ → HasSameSpinAndCocycleDefect B₂ B₃ → HasSameSpinAndCocycleDefect B₁ B₃) ∧
  (∀ Ω Ω' g h, IsIsoOver B₁ B₂ Ω g → IsIsoOver B₂ B₃ Ω' h →
    IsIsoOver B₁ B₃ (Ω ∩ Ω') fun a x => h a x * g a x) ∧
  (∀ Ω g, IsIsoOver B₁ B₂ Ω g → IsIsoOver B₂ B₁ Ω fun a x => star (g a x)) ∧
  (∀ (S : Set X) g, S.Finite → (∀ a b, ∀ x ∈ 𝒜.overlap a b, (B₂.liftedTransition a b x).1 = (B₁.liftedTransition a b x).1 ∧
    (B₂.liftedTransition a b x).2.1 = (B₁.liftedTransition a b x).2.1) → IsIsoOver B₁ B₂ Sᶜ g → HasSameSpinAndCocycleDefect B₁ B₂) ∧
  (HasSameSpinAndCocycleDefect B₁ B₂ → ∀ (Ω : Set X) (J : Type) (a : J → Fin 𝒜.numCharts) (O : J → Set X) (u : J → RealFourSpace → GaugeAmbientAlgebra r s),
    (∀ j, IsOpen (O j) ∧ O j ⊆ (𝒜.chart (a j)).source ∧ IsSmoothUnitaryOn (u j) (𝒜.chartTargetOver (O j) (a j))) →
    Ω = ⋃ j, O j → (∀ i j, ∀ x ∈ 𝒜.chartTargetOver (O i ∩ O j) (a i), u i x * SpinGaugeMonoid.gaugePart (B₁.liftedTransition (a i) (a j)) x =
      SpinGaugeMonoid.gaugePart (B₂.liftedTransition (a i) (a j)) x * u j (𝒜.transition (a i) (a j) x)) →
    ∃ g, IsIsoOver B₁ B₂ Ω g ∧ ∀ j, EqOn (g (a j)) (u j) (𝒜.chartTargetOver (O j) (a j)))

def IsoExtendsOffFiniteSet : Prop := ∀ (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
    [CompactSpace X] [IsManifold (𝓡 4) ∞ X] (r s : ℕ) (V : Type) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V) (𝒜 : FiniteAtlas X) (S : Set X),
    P.IsQuaternionicUnitary → S.Finite → ∃ Ω : Set X, IsOpen Ω ∧ closure Ω ⊆ Sᶜ ∧ ∀ (B₁ B₂ : LiftedPrincipalBundle P 𝒜) g, HasSameSpinAndCocycleDefect B₁ B₂ →
    IsIsoOver B₁ B₂ Ω g → ∃ g', IsIsoOver B₁ B₂ Sᶜ g'

def ExistsLimitBundle : Prop := ForallSequencesOfBundles fun X _ _ _ _ _ _ _ _ P 𝒜 B ι l M' Bn M c => ∀ (S : Set X) g c',
  ConvergesChartwiseOff (l : Filter ι) M' M c S g c' → ∃ B' : LiftedPrincipalBundle P 𝒜, HasSameSpinAndCocycleDefect B B' ∧
    TendstoTransitionAfterGauge (l : Filter ι) Bn B' S g ∧ ∀ M₁ : CompatibleMetric B', M₁.frame = M'.frame → M₁.IsSmoothConfiguration c'

def NearbyBundlesGaugeIsomorphic : Prop := ForallSequencesOfBundles fun X _ _ _ r s _ _ _ P 𝒜 B ι l _ Bn _ _ =>
  ∀ (S : Set X) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (B' : LiftedPrincipalBundle P 𝒜), S.Finite →
  (∀ᶠ n in (l : Filter ι), HasSameSpinAndCocycleDefect B (Bn n)) → HasSameSpinAndCocycleDefect B B' →
  (∀ a, EventuallyUnitaryLocally l (fun n => g n a) (𝒜.chartTargetOver Sᶜ a)) → TendstoTransitionAfterGauge (l : Filter ι) Bn B' S g →
  ∀ Ω, IsOpen Ω → closure Ω ⊆ Sᶜ → ∃ u : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s),
    (∀ᶠ n in (l : Filter ι), IsIsoOver (Bn n) B' Ω (u n)) ∧
    ∀ a, TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver Ω a) (fun n x => u n a x * star (g n a x)) fun _ => 1

def ExistsChartwiseLimitOffFinite : Prop := ForallSequencesOfBundles fun X _ _ _ _ _ _ _ _ P 𝒜 B ι l M' Bn M c => ∀ S : Set X, S.Finite →
  (∀ a, Convex ℝ (𝒜.chartTarget a)) → ConvergentFrameFamily (l : Filter ι) M' M c →
  (∀ a, EventuallyJetBoundedLocally P l (fun n => (M n).localConfiguration (c n) a) (𝒜.chartTargetOver Sᶜ a)) →
  (∀ a, EventuallyJetBoundedPunctured P l (fun n => (M n).localConfiguration (c n) a) (𝒜.chartTargetOver S a)) →
  ∃ (B' : LiftedPrincipalBundle P 𝒜) (g : _) (c' : _), ConvergesChartwiseOff (l : Filter ι) M' M c S g c' ∧ HasSameSpinAndCocycleDefect B B' ∧
    TendstoTransitionAfterGauge (l : Filter ι) Bn B' S g ∧ (∀ M₁ : CompatibleMetric B', M₁.frame = M'.frame → M₁.IsSmoothConfiguration c') ∧
    ∀ᶠ n in (l : Filter ι), ∃ h, IsIsoOver (Bn n) B' Sᶜ h

def EnergyLossQuantizedAtFinitePoints : Prop := ForallSequencesOfBundles fun X _ _ _ r s _ _ _ P 𝒜 _ ι l M' _ M c =>
  ∀ (S : Finset X) g c' (B' : LiftedPrincipalBundle P 𝒜) (M₁ : CompatibleMetric B'), ConvergesChartwiseOff (l : Filter ι) M' M c S g c' →
  M₁.frame = M'.frame → M₁.IsSmoothConfiguration c' →
  (∀ p ∈ S, ∃ a, p ∈ (𝒜.chart a).source ∧
    ∃ R κ E, BoundedEnergyOnBall l (fun n => (M n).localConfiguration (c n) a) (𝒜.chart a p) R (M'.frame a) κ E) →
  ∃ m : X → GaugeFactor r s → ℕ, (∀ p f, f.isRight → m p f = 0) ∧
    (∀ p ∈ S, m p = 0 → ∀ a, p ∈ (𝒜.chart a).source →
      𝒜.chart a p ∉ concentrationSet l (fun n => ((M n).localConfiguration (c n) a).fieldStrengthNormSq) (𝒜.chartTarget a)) ∧
    (∀ φ : X → ℝ, Continuous φ → ∀ f,
      Tendsto (fun n => (M n).frameGeometry.integral fun a x =>
          𝒜.localize φ a x * factorNormSq f (selfDualFieldStrength ((M n).frame a) ((c n).potential a) x)) l
        (𝓝 (M₁.frameGeometry.integral fun a x => 𝒜.localize φ a x * factorNormSq f (selfDualFieldStrength (M₁.frame a) (c'.potential a) x))) ∧
      Tendsto (fun n => (M n).frameGeometry.integral fun a x =>
          𝒜.localize φ a x * factorNormSq f (antiSelfDualFieldStrength ((M n).frame a) ((c n).potential a) x)) l
        (𝓝 ((M₁.frameGeometry.integral fun a x => 𝒜.localize φ a x * factorNormSq f (antiSelfDualFieldStrength (M₁.frame a) (c'.potential a) x)) +
          ∑ p ∈ S, 8 * Real.pi ^ 2 * m p f * φ p))) ∧
    ∀ f, Tendsto (fun n => (M n).topologicalCharge f (c n).potential) l (𝓝 (M₁.topologicalCharge f c'.potential - ∑ p ∈ S, (m p f : ℝ)))

end MonopoleEquations
