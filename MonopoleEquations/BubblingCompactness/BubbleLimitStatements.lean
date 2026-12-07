import MonopoleEquations.BubblingCompactness.BlowUpScalingStatements
import MonopoleEquations.BubbleTreeModels.BubbleTree
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

def ExistsLimitWithEnergyAtoms : Prop := ∀ (X : Type) [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X]
  [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] (r s : ℕ) (V : Type)
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (P : QuaternionicRepresentation r s V)
  (𝒜 : FiniteAtlas X) (B : LiftedPrincipalBundle P 𝒜) (M : ℝ → CompatibleMetric B) (ι : Type) (l : Ultrafilter ι) (Bn : ι → B.EquivalentOffFinite)
  (tn : ι → ℝ) (t' : ℝ) (c : ι → Configuration 𝒜 r s V) (S : Finset X), P.IsQuaternionicUnitary → 𝒜.HasConvexCharts → CompatibleMetric.IsSmoothFamily M →
  Tendsto tn l (𝓝 t') → (∀ᶠ n in (l : Filter ι), ((Bn n).metric M (tn n)).IsSmoothConfiguration (c n)) →
  (∀ a, EventuallyJetBoundedLocally P l (fun n => (M (tn n)).localConfiguration (c n) a) (𝒜.chartTargetOver (↑S)ᶜ a)) →
  (∀ a, EventuallyJetBoundedPunctured P l (fun n => (M (tn n)).localConfiguration (c n) a) (𝒜.chartTargetOver (↑S) a)) →
  (∀ p ∈ S, ∃ a, p ∈ (𝒜.chart a).source ∧
    ∃ R κ E, BoundedEnergyOnBall l (fun n => (M (tn n)).localConfiguration (c n) a) (𝒜.chart a p) R ((M t').frame a) κ E) →
  ∃ (B' : B.EquivalentOffFinite) (c' : Configuration 𝒜 r s V) (g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (m : X → GaugeFactor r s → ℕ),
    TendstoModGaugeOffFinite l M Bn tn c B' t' c' S g ∧
    (∀ a, ConvergesAfterGauge P l (fun n => (M (tn n)).localConfiguration (c n) a) (fun n => g n a)
      ⟨𝒜.chartTargetOver (↑S)ᶜ a, (M t').frame a, c'.potential a, c'.matterField a⟩) ∧
    (∀ p f, f.isRight → m p f = 0) ∧
    (∀ p ∈ S, m p = 0 → ∀ a, p ∈ (𝒜.chart a).source →
      𝒜.chart a p ∉ concentrationSet l (fun n => ((M (tn n)).localConfiguration (c n) a).fieldStrengthNormSq) (𝒜.chartTarget a)) ∧
    ((∀ p ∈ S, m p ≠ 0) → EnergyConcentration l M tn c t' c' S m) ∧
    EnergyConcentration l M tn c t' c' (S.filter fun p => m p ≠ 0) m ∧
    ∀ f, Tendsto (fun n => ((Bn n).metric M (tn n)).topologicalCharge f (c n).potential) l
      (𝓝 ((B'.metric M t').topologicalCharge f c'.potential - ∑ p ∈ S, (m p f : ℝ)))

def BubbleLimitWithEnergyAtoms : Prop := ForallRepresentation fun r s V _ _ P _ => ∀ (ι : Type) (l : Ultrafilter ι)
  (D : ι → LocalConfiguration r s V) (S : Finset RealFourSpace) (E : ℝ), EventuallySmoothLocally l D univ →
  TendstoSmoothLocally (l : Filter ι) univ (fun n => (D n).frame) Frame.flat → EventuallyJetBoundedLocally P l D (↑S)ᶜ → EventuallyJetBoundedPunctured P l D ↑S →
  (∀ R ε : ℝ, 0 < ε → ∀ᶠ n in (l : Filter ι), (∀ y ∈ ball (0 : RealFourSpace) R, ‖selfDualFieldStrength (D n).frame (D n).potential y‖ ≤ ε) ∧
    (∫ y in ball (0 : RealFourSpace) R, (D n).fieldStrengthNormSq y) ≤ E) →
  ∃ (v : TwoChartConnection r s) (u : ι → RealFourSpace → GaugeAmbientAlgebra r s) (Φ' : RealFourSpace → V) (m : RealFourSpace → GaugeFactor r s → ℕ) (μ : GaugeFactor r s → ℕ),
    v.IsSmoothAntiSelfDual ∧ ContDiff ℝ ∞ Φ' ∧ ConvergesAfterGauge P l D u ⟨(↑S)ᶜ, Frame.flat, v.potential, Φ'⟩ ∧
    Integrable v.energyDensity ∧ v.energy ≤ E ∧ v.energy = 8 * Real.pi ^ 2 * ∑ f, (μ f : ℝ) ∧
    (∀ z ∈ S, m z = 0 → z ∉ concentrationSet l (fun n => (D n).fieldStrengthNormSq) univ) ∧
    ∀ φ : RealFourSpace → ℝ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun n => ∫ y, φ y * antiSelfDualEnergyDensity (D n).frame (D n).potential y) l
        (𝓝 ((∫ y, φ y * v.energyDensity y) + ∑ z ∈ S, (8 * Real.pi ^ 2 * ∑ f, (m z f : ℝ)) * φ z))

end MonopoleEquations
