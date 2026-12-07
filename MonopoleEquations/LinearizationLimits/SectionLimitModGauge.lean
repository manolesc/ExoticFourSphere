import MonopoleEquations.LinearizationLimits.ExtendedTransportConvergence
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SectionLimitModGauge
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}

theorem exists_tendstoVanishingNearSections [Fact StandardRepresentationsCompatible] [Fact AtlasPropertiesHold] [Fact ExtensionByZeroProperties] [Fact AtlasShrinkingExists] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure]
    [Fact UniformContDiffBoundComp] {B : LiftedPrincipalBundle P 𝒜} {M : ℝ → CompatibleMetric B} (hP : P.IsQuaternionicUnitary) {ι : Type} {l : Ultrafilter ι}
    {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ} {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ} {c' : Configuration 𝒜 r s V}
    {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hR : TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ρ : SpinGaugeMonoid r s → W →L[ℝ] W} (hρ : IsQuotientOrthogonalRep P ρ) {σ : 𝒜.LocalFamily W} (hσ : σ ∈ (B'.1.associatedCocycle ρ).smoothSections)
    (hvan : 𝒜.VanishesNear S σ) : ∃ σn, TendstoVanishingNearSections (l : Filter ι) S g ρ Bn σn σ := by
  have hA := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hValid : ∀ (B₁ : LiftedPrincipalBundle P 𝒜) (_ : CompatibleMetric B₁), (B₁.associatedCocycle ρ).IsOrthogonalCocycle := fun B₁ M₁ =>
    ((Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B₁ M₁ hP).2.2.2 W ρ hρ
  have hE := fun (κ : TransitionCocycle 𝒜 W) (hκ : κ.IsOrthogonalCocycle) => (Fact.out : ExtensionByZeroProperties) X 𝒜 W κ hκ
  obtain ⟨O, hO, hSO, hv⟩ := hvan
  obtain ⟨χ, hχ⟩ := ((Fact.out : AtlasShrinkingExists) X 𝒜).1
  have hSc := isOpen_compl_finset S
  obtain ⟨K, hKdef⟩ : ∃ K : Fin 𝒜.numCharts → Set RealFourSpace, K = fun a => tsupport (χ a) \ 𝒜.chartTargetOver O a := ⟨_, rfl⟩
  have hKc : ∀ a, IsCompact (K a) := fun a => by
    rw [hKdef]; exact (hχ.hasCompactSupport a).isCompact.diff (hA.isOpen_chartImage O hO a)
  have hKS : ∀ a, K a ⊆ 𝒜.chartTargetOver (↑S)ᶜ a := by
    intro a y hy
    rw [hKdef] at hy
    exact ⟨hχ.tsupport_subset a hy.1, fun hyS => hy.2 ⟨hχ.tsupport_subset a hy.1, hSO hyS⟩⟩
  have hKU : ∀ a, K a ⊆ 𝒜.chartTarget a := fun a y hy => (hKS a hy).1
  have hfK : ∀ a y, y ∉ K a → cutoffSqSmul χ σ a y = 0 := by
    intro a y hy
    rw [hKdef] at hy
    by_cases h1 : y ∈ tsupport (χ a)
    · have h2 : y ∈ 𝒜.chartTargetOver O a := by
        by_contra h; exact hy ⟨h1, h⟩
      simp [cutoffSqSmul, hv a y h2]
    · simp [cutoffSqSmul, image_eq_zero_of_notMem_tsupport h1]
  have hfs : ∀ a, ContDiff ℝ ∞ (cutoffSqSmul χ σ a) := fun a => contDiff_cutoffSqSmul hχ a (hA.isOpen_chartTarget a) (hσ.1.1 a)
  have hfT : ∀ a, tsupport (cutoffSqSmul χ σ a) ⊆ K a := fun a => tsupport_subset_of_eq_zero (hKc a).isClosed (hfK a)
  refine ⟨fun n b x => ∑ a, ((Bn n).1.associatedCocycle ρ).extendByZero a (inverseGaugeTransport ρ (g n a) (cutoffSqSmul χ σ a)) b x, ⟨O, hO, hSO, ?_⟩,
    fun b => ?_⟩
  · have hev : ∀ᶠ n in (l : Filter ι), ∀ a, ∃ N, IsOpen N ∧ K a ⊆ N ∧ IsSmoothUnitaryOn (g n a) N :=
      Filter.eventually_all.2 fun a => eventually_exists_isSmoothUnitaryOn_of_isCompact (hR.eventuallyUnitary a) (hKS a) (hKc a)
    filter_upwards [hev] with n hn
    refine ⟨?_, fun b x hx => Finset.sum_eq_zero fun a _ => extendByZero_eq_zero _ a b _ x fun hxo => inverseGaugeTransport_eq_zero _ _ _ ?_⟩
    · have e : (fun b x => ∑ a, ((Bn n).1.associatedCocycle ρ).extendByZero a (inverseGaugeTransport ρ (g n a) (cutoffSqSmul χ σ a)) b x) =
          ∑ a, ((Bn n).1.associatedCocycle ρ).extendByZero a (inverseGaugeTransport ρ (g n a) (cutoffSqSmul χ σ a)) := by
        funext b x; simp [Finset.sum_apply]
      rw [e]
      refine Submodule.sum_mem _ fun a _ => ?_
      obtain ⟨N, hN, hKN, hUN⟩ := hn a
      have hh : ContDiff ℝ ∞ (inverseGaugeTransport ρ (g n a) (cutoffSqSmul χ σ a)) :=
        contDiff_inverseGaugeTransport hρ.contDiff hN hUN.contDiffOn (hfs a) ((hfT a).trans hKN)
      exact ((hE _ (hValid _ ((Bn n).metric M (tn n)))) a (K a) (hKc a) (hKU a)).1 _ hh
        (tsupport_subset_of_eq_zero (hKc a).isClosed fun y hy => inverseGaugeTransport_eq_zero _ _ _ (hfK a y hy)) |>.1
    · obtain ⟨hψ, -⟩ := transition_mem_chartTargetOver (Ω := O) hxo hx.2
      simp [cutoffSqSmul, hv a _ hψ]
  · have hU := hA.isOpen_chartImage _ hSc b
    have hV' := hValid B'.1 (B'.metric M t')
    have hσeq := (hE _ hV' b ∅ isCompact_empty (empty_subset _)).2.2 χ hχ ⟨σ, hσ⟩
    have hterm : ∀ a ∈ (Finset.univ : Finset (Fin 𝒜.numCharts)), TendstoSmoothLocally (l : Filter ι) (𝒜.chartTargetOver (↑S)ᶜ b)
        (fun n x => ρ (1, 1, g n b x) (((Bn n).1.associatedCocycle ρ).extendByZero a (inverseGaugeTransport ρ (g n a) (cutoffSqSmul χ σ a)) b x))
        ((B'.1.associatedCocycle ρ).extendByZero a (cutoffSqSmul χ σ a) b) := fun a _ =>
      tendstoSmoothLocally_extendByZero_inverseGaugeTransport hA hρ Bn B' S g hR.eventuallyUnitary hR.tendsto_transition a b (hfs a) (hKc a) (hKS a) (hfK a)
        (((hE _ hV' a (K a) (hKc a) (hKU a)).1 _ (hfs a) (hfT a)).1.1.1 b |>.mono fun x hx => hx.1)
    refine (TendstoSmoothLocally.sum Finset.univ hU hterm).congr_of_forall_eq (fun n x => ?_) (fun x => ?_)
    · simp [gaugeAction, map_sum]
    · have := congrFun (congrFun hσeq b) x
      simp only [Finset.sum_apply] at this
      exact this
end SectionLimitModGauge

theorem existsTransportedSectionSequence [Fact StandardRepresentationsCompatible] [Fact AtlasPropertiesHold] [Fact ExtensionByZeroProperties] [Fact AtlasShrinkingExists] [Fact TendstoSmoothLocallyProperties]
    [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] : ExistsTransportedSectionSequence := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP _ ι l Bn tn cn B' t' c' S g hR _ W _ _ _ ρ hρ σ hσ hvan
  exact SectionLimitModGauge.exists_tendstoVanishingNearSections hP hR hρ hσ hvan

instance instFactTransitionSections
    [Fact StandardRepresentationsCompatible] [Fact AtlasPropertiesHold] [Fact ExtensionByZeroProperties] [Fact AtlasShrinkingExists] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure]
    [Fact UniformContDiffBoundComp] : Fact ExistsTransportedSectionSequence := ⟨existsTransportedSectionSequence⟩

end MonopoleEquations
