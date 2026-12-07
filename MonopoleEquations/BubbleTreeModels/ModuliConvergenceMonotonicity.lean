import MonopoleEquations.BubbleTreeModels.StabilizedConfigurationAdmissible
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace ModuliLimitConvergence

section
variable {r s : ℕ} {ι E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {l l' : Filter ι}

lemma tendstoSmoothLocally_mono (hl : l' ≤ l) {U : Set E} {f : ι → E → W} {g : E → W} (h : TendstoSmoothLocally l U f g) :
    TendstoSmoothLocally l' U f g :=
  ⟨h.isOpen, h.contDiffOn, fun x hx k => by
    obtain ⟨ρ, hρ, H⟩ := h.tendsto_iteratedFDeriv x hx k
    exact ⟨ρ, hρ, fun ε hε => (H ε hε).filter_mono hl⟩⟩

lemma eventuallyUnitaryLocally_mono (hl : l' ≤ l) {g : ι → RealFourSpace → GaugeAmbientAlgebra r s} {U : Set RealFourSpace} (h : EventuallyUnitaryLocally l g U) :
    EventuallyUnitaryLocally l' g U := fun x hx => by
  obtain ⟨ρ, hρ, H⟩ := h x hx
  exact ⟨ρ, hρ, H.filter_mono hl⟩
end

variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

lemma tendstoModGaugeOffFinite_mono {ι : Type} {l l' : Filter ι} (hl : l' ≤ l) {B : LiftedPrincipalBundle P 𝒜} {M : ℝ → CompatibleMetric B}
    {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ} {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ} {c' : Configuration 𝒜 r s V}
    {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (h : TendstoModGaugeOffFinite l M Bn tn cn B' t' c' S g) :
    TendstoModGaugeOffFinite l' M Bn tn cn B' t' c' S g :=
  ⟨h.tendsto_time.mono_left hl, h.limit_isConfiguration, fun a => eventuallyUnitaryLocally_mono hl (h.eventuallyUnitary a), fun a => tendstoSmoothLocally_mono hl (h.tendsto_potential a),
    fun a => tendstoSmoothLocally_mono hl (h.tendsto_matterField a), fun a b => tendstoSmoothLocally_mono hl (h.tendsto_transition a b)⟩

lemma tendstoSectionsModGauge_mono {ι W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {l l' : Filter ι} (hl : l' ≤ l)
    {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {ρ : GaugeAmbientAlgebra r s → W → W} {u : ι → 𝒜.LocalFamily W} {u' : 𝒜.LocalFamily W}
    (h : TendstoSectionsModGauge l S g ρ u u') : TendstoSectionsModGauge l' S g ρ u u' := fun a => tendstoSmoothLocally_mono hl (h a)

lemma gaugeTransform_sum_smul_fst {N k : ℕ} (h : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (e : Fin k → ℝ) (ξ : Fin k → ThickenedTargetSpace 𝒜 V N) :
    (ThickenedTargetSpace.gaugeTransform P h (∑ c, e c • ξ c)).1 = (∑ c, e c • ThickenedTargetSpace.gaugeTransform P h (ξ c)).1 := by
  funext a x
  simp [ThickenedTargetSpace.gaugeTransform, Prod.fst_sum, Finset.sum_apply, map_sum, map_smul]

variable [FiniteDimensional ℝ V] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {B : LiftedPrincipalBundle P 𝒜} (hB : GaugeEquivalentOffFinite B B)
  (𝒟 : DeformationPath B)
include hB

lemma stabilizedSection_mem_thickeningSpace [Fact ThickeningSpaceGaugeNaturality] (hS : StandingHypotheses 𝒟) (p : ThickeningChoice 𝒜 r s V) (hp : p.IsAdmissible B) (B₁ : B.EquivalentOffFinite)
    (z : StabilizedConfiguration 𝒜 r s V p.numWords) (hz : z.IsSolution (B₁.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation) :
    z.stabilizedSection (B₁.metric 𝒟.metric) ∈ p.chiralAdjointSolutionSet (B₁.metric 𝒟.metric z.time) z.configuration ∧
    (z.normSq (B₁.metric 𝒟.metric) = 0 → p.extension.IsSolution (B₁.metric 𝒟.metric z.time) (𝒟.coupling z.time) (𝒟.perturbation z.time) z.configuration) := by
  have hΦ : (z.gaugeTransform (B₁.metric 𝒟.metric) (fun _ _ => 1)).configuration.matterField = z.configuration.matterField := by
    funext a x
    simp [StabilizedConfiguration.gaugeTransform, CompatibleMetric.applyGauge, hS.isAdmissible.groupAction_one]
  have h := (@Fact.out ThickeningSpaceGaugeNaturality _) r s V X P 𝒜 B hB 𝒟 hS p hp B₁ B₁ z
    (z.gaugeTransform (B₁.metric 𝒟.metric) (fun _ _ => 1)) (fun _ _ => 1) (isBundleIsomorphism_one B₁.1) hz.isSmoothConfiguration hz.matterField_mem_smoothSections
    (hΦ ▸ hz.matterField_mem_smoothSections) ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
  exact h.2.2 hz

end ModuliLimitConvergence
end MonopoleEquations
