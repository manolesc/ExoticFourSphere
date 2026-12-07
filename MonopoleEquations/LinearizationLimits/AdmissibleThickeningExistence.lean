import MonopoleEquations.LinearizationLimits.GoodRegions
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace GoodRegionSelection
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X} {B : LiftedPrincipalBundle P 𝒜}
  {𝒟 : DeformationPath B}

theorem exists_thickening_chosen_of_solutionsAvoidDomainBoundary [Fact ThickenedSolutionAPrioriBound] [Fact ExistsLargeShift] [Fact WordValuesUniformlyBounded] [Fact ExistsFiniteSurjectiveWords] [Fact ExistsSolutionFamilyLimit] [Fact TrueSolutionsCorrespond]
    [Fact ThickeningSurjectiveOfSubset] [Fact LinearizationMapsSections] [Fact LinearizedSurjectivityIsOpen] [Fact BlockwiseSurjectiveIsOpen] [Fact StabilizerActsTriviallyIsOpen] [Fact CurvatureEnergyBound]
    [Fact HasSmoothSectionCalculus] [Fact AtlasPropertiesHold] [Fact HasAssociatedBundleCocycles] [Fact TopologicalChargeIndepConnection]
    (hB : GaugeEquivalentOffFinite B B) (hS : StandingHypotheses 𝒟) {E : BlockWeightedExtension V} (hE : E.IsAdmissible P) (hW : SolutionsAvoidDomainBoundary 𝒟 E) :
    ∃ p b ε δ, p.extension = E ∧ IsGoodThickeningOnRegion 𝒟 p b ε δ := by
  obtain ⟨b, hb1, hMT⟩ := (Fact.out : ThickenedSolutionAPrioriBound) r s V X P 𝒜 B hB 𝒟 hS E hE
  obtain ⟨m, hm⟩ := (Fact.out : ExistsLargeShift) r s V X P 𝒜 B 𝒟.metric hS.isAdmissible 𝒟.isSmoothFamily_metric (b + 1)
  obtain ⟨F, hF, hFg⟩ := (Fact.out : ExistsFiniteSurjectiveWords) r s V X P 𝒜 B hB 𝒟 hS E (b + 1) m hE hW hm
  have hm0 : 0 < m := lt_of_lt_of_le one_pos hm.1
  obtain ⟨hparam, hN, -⟩ := (Fact.out : ThickeningSurjectiveOfSubset) r s V X P 𝒜 B (𝒟.metric 0) hS.isAdmissible E m F hm0 hF
  have hC : ∀ i, ∃ C : ℝ, ∀ t ∈ Icc (-1 : ℝ) 2, ∀ (B' : B.EquivalentOffFinite) c, (B'.metric 𝒟.metric t).IsSmoothConfigurationSection c →
      𝒜.IsNormBoundedBy c.matterField (b + 1) → 𝒜.IsNormBoundedBy ((𝒟.metric t).localSelfDualCurvature c.potential) (b + 1) → ∀ w' ∈ ((thickeningOfWords E m F).word i).subwords,
        𝒜.IsNormBoundedBy ((B'.metric 𝒟.metric t).wordValue m c w') C := fun i => by
    obtain ⟨C, hC⟩ := (Fact.out : WordValuesUniformlyBounded) r s V X P 𝒜 B 𝒟.metric hS.isAdmissible 𝒟.isSmoothFamily_metric (b + 1) m hm _ (hparam.2.1 i)
    exact ⟨C, fun t ht B' c h1 h2 h3 w' hw' => (hC t ht B' c h1 h2 h3 w' hw').1⟩
  choose C hC using hC
  obtain ⟨κv, hκv0, hCle⟩ : ∃ κv : ℝ, 0 ≤ κv ∧ ∀ i, C i ≤ κv :=
    ⟨∑ i, |C i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i => (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |C i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))⟩
  have hwd : ∀ ε B' z, MemThickenedRegion 𝒟 (thickeningOfWords E m F) b ε B' z → z.time ∈ Icc (-1 : ℝ) 2 → ∀ i,
      ∀ w ∈ ((thickeningOfWords E m F).word i).subwords, 𝒜.IsNormBoundedBy ((B'.metric 𝒟.metric z.time).wordValue (thickeningOfWords E m F).shift z.configuration w) κv :=
    fun ε B' z h ht i w hw => isNormBoundedBy_mono (hC i z.time ht B' z.configuration ⟨h.isSolution.isSmoothConfiguration, h.isSolution.matterField_mem_smoothSections⟩ (isNormBoundedBy_of_lt h.matterFieldNormLt)
      (isNormBoundedBy_of_lt h.norm_selfDualFieldStrength_lt) w hw) (hCle i)
  obtain ⟨θ, hθ, hMTθ⟩ := hMT (b + 1)
  obtain ⟨Nκ, hNκ, hNκle⟩ : ∃ Nκ : ℝ, 0 < Nκ ∧ ((thickeningOfWords E m F).numWords : ℝ) * κv ≤ Nκ :=
    ⟨((thickeningOfWords E m F).numWords : ℝ) * κv + 1, by positivity, by linarith⟩
  obtain ⟨ε0, hε0, hε0a, hε0b⟩ : ∃ ε0 : ℝ, 0 < ε0 ∧ ε0 ≤ 1 / 2 ∧ ε0 ≤ θ / Nκ :=
    ⟨min (1 / 2) (θ / Nκ), lt_min (by norm_num) (div_pos hθ hNκ), min_le_left _ _, min_le_right _ _⟩
  have hgood1 : ∀ ε, 0 ≤ ε → ε ≤ ε0 → ∀ B' z, MemThickenedRegion 𝒟 (thickeningOfWords E m F) b ε B' z → z.time ∈ Icc (-1 : ℝ) 2 →
      z.MatterFieldNormLt b ∧ 𝒜.IsNormBoundedBy ((𝒟.metric z.time).localSelfDualCurvature z.configuration.potential) b := by
    intro ε hε hεle B' z h ht
    obtain ⟨hg, hgF, -, -⟩ := params_small_of_regular hB hS hparam hE hε h
    have hU : ∀ γ : StandardInnerSpace (thickeningOfWords E m F).numWords, ‖γ‖ < ε →
        𝒜.IsNormBoundedBy ((thickeningOfWords E m F).wordCombination (B'.metric 𝒟.metric z.time) z.configuration γ) θ := fun γ hγ => by
      refine isNormBoundedBy_mono (wordCombination_isNormBoundedBy _ _ _ γ fun i => hwd ε B' z h ht i _ (mem_subwords_self _)) ?_
      have h1 : ‖γ‖ ≤ θ / Nκ := (hγ.le.trans hεle).trans hε0b
      calc ((thickeningOfWords E m F).numWords : ℝ) * κv * ‖γ‖ ≤ Nκ * ‖γ‖ := mul_le_mul_of_nonneg_right hNκle (norm_nonneg _)
        _ ≤ Nκ * (θ / Nκ) := mul_le_mul_of_nonneg_left h1 hNκ.le
        _ = θ := by field_simp
    exact hMTθ (thickeningOfWords E m F) rfl B' z h.isSolution ht (isNormBoundedBy_of_lt h.matterFieldNormLt) ((hgF.le.trans hεle).trans hε0a)
      (hU _ hg) (hU _ hgF)
  obtain ⟨κE, hκE⟩ := (Fact.out : CurvatureEnergyBound) r s V X P 𝒜 B hB 𝒟 hS (b + 1)
  obtain ⟨κc, hκc⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (𝒟.contDiff_coupling.continuous.continuousOn (s := Icc (-1 : ℝ) 2))
  have hev := eventually_good_one_div_succ (κ := max κE κc) hB hS hE hW hm hF hFg
    (fun t ht B' A h1 h2 h3 => (hκE t ht B' A h1 h2 h3).trans (le_max_left _ _))
    (fun t ht => (hκc t ht).trans (le_max_right _ _))
  have hsmall : ∀ᶠ (j : ℕ) in atTop, 1 / ((j : ℝ) + 1) < ε0 :=
    (tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 ε0 hε0
  obtain ⟨j, hgj, hsj⟩ := (hev.and hsmall).exists
  refine ⟨thickeningOfWords E m F, b, 1 / ((j : ℝ) + 1), 1 / ((j : ℝ) + 1), rfl, ?_⟩
  exact {
    isAdmissible_and_bounds := ⟨hparam, hN, (one_div_natCast_add_one_pos_le j).1, (one_div_natCast_add_one_pos_le j).2, (one_div_natCast_add_one_pos_le j).1, (one_div_natCast_add_one_pos_le j).2⟩
    extension_isAdmissible_onRegion := hE
    good_region := fun B' z h ht => by
      have ht' : z.time ∈ Icc (-1 : ℝ) 2 :=
        ⟨by linarith [ht.1, (one_div_natCast_add_one_pos_le j).2], by linarith [ht.2, (one_div_natCast_add_one_pos_le j).2]⟩
      obtain ⟨a1, a2⟩ := hgood1 _ (one_div_natCast_add_one_pos_le j).1.le hsj.le B' z h ht'
      obtain ⟨f1, f2, f3⟩ := hgj.1 B' z h ht
      exact ⟨a1, f1, f2, a2, f3⟩
    exists_closed_domain_thickenedInterval := ⟨closure (regularTimeNorms 𝒟 (thickeningOfWords E m F) b (1 / ((j : ℝ) + 1))), hgj.2, isClosed_closure,
      fun B' z h ht => subset_closure ⟨B', z, h, ht, rfl⟩⟩
    exists_wordValue_bound := ⟨κv, fun B' z h ht => hwd _ B' z h ht⟩
    exists_limit := fun ι l Bn z hT => by
      have h2 : IsBoundedSolutionFamilyOnWideInterval (l : Filter ι) 𝒟 (thickeningOfWords E m F) (b + 1) Bn z := hT.mono fun n h =>
        ⟨h.1, ⟨by linarith [h.2.1.1], by linarith [h.2.1.2]⟩,
          fun a x hx => (h.2.2.1 a x hx).le.trans (by linarith), h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
          fun a x hx => (h.2.2.2.2.2.2 a x hx).trans (by linarith)⟩
      obtain ⟨B', z', S, g, m', hT', -⟩ :=
        (Fact.out : ExistsSolutionFamilyLimit) r s V X P 𝒜 B hB 𝒟 hS _ (b + 1) hparam hE hm ι l Bn z h2
      exact ⟨B', z', S, g, m', hT'⟩
    solutions_bounded_and_free := fun t ht c hsol hΩ => by
      obtain ⟨hsol0, -, -, -⟩ :=
        ((Fact.out : TrueSolutionsCorrespond) r s V X P 𝒜 B hB 𝒟 hS _ hparam hE ⟨B, hB⟩).1 t c hsol
      have hBA : HasAssociatedBundleCocycles := @Fact.out HasAssociatedBundleCocycles _
      have hPv : B.positiveActionCocycle.IsOrthogonalCocycle := (hBA B.adjointCocycle hS.isAdmissible : B.HasOrthogonalAssociatedCocycles B.adjointCocycle).positiveActionCocycle_isOrthogonalCocycle
      obtain ⟨b', -, hb'⟩ := exists_isNormBoundedBy_of_smoothSection (𝒟.metric t).frameGeometry hPv hsol.isSmoothConfiguration.isSmoothSection
      have hbd : 𝒜.IsNormBoundedBy (𝒜.indicatorTarget c.matterField) b' := fun a x hx => by
        simp only [FiniteAtlas.indicatorTarget, Set.indicator_of_mem hx]; exact hb' a x hx
      have ht2 : t ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨θ', hθ', hMT'⟩ := hMT b'
      have hU0 : 𝒜.IsNormBoundedBy ((thickeningOfWords E m F).wordCombination (LiftedPrincipalBundle.EquivalentOffFinite.metric (⟨B, hB⟩ : B.EquivalentOffFinite) 𝒟.metric t) ⟨c.potential, 𝒜.indicatorTarget c.matterField⟩ 0) θ' := by
        rw [wordCombination_zero]; intro a x _; simpa using hθ'.le
      obtain ⟨h1, h2⟩ := hMT' (thickeningOfWords E m F) rfl ⟨B, hB⟩ ⟨t, ⟨c.potential, 𝒜.indicatorTarget c.matterField⟩, 0, 0⟩ hsol0 ht2 hbd
        (by rw [norm_zero]; norm_num) hU0 hU0
      refine ⟨fun a x hx => ?_, h2, ?_⟩
      · have := h1 a x hx
        simp only [FiniteAtlas.indicatorTarget, Set.indicator_of_mem hx] at this
        exact this.le
      · have hlev : TopologicalChargeGE 𝒟 ⟨B, hB⟩ t c.potential := fun f =>
          le_of_eq ((@Fact.out TopologicalChargeIndepConnection _) (𝒟.metric t) hS.isAdmissible (𝒟.isConnection_referencePotential t) hsol.isSmoothConfiguration.isConnection f)
        exact (hW ⟨B, hB⟩ t ht c hsol hlev (subset_closure hΩ)).2.stabilizerActsTrivially }

end GoodRegionSelection

theorem exists_thickening_chosen [Fact ThickenedSolutionAPrioriBound] [Fact ExistsLargeShift] [Fact WordValuesUniformlyBounded] [Fact ExistsFiniteSurjectiveWords] [Fact ExistsSolutionFamilyLimit]
    [Fact TrueSolutionsCorrespond] [Fact ThickeningSurjectiveOfSubset] [Fact LinearizationMapsSections] [Fact LinearizedSurjectivityIsOpen] [Fact BlockwiseSurjectiveIsOpen] [Fact StabilizerActsTriviallyIsOpen]
    [Fact CurvatureEnergyBound] [Fact HasSmoothSectionCalculus] [Fact AtlasPropertiesHold] [Fact HasAssociatedBundleCocycles] [Fact TopologicalChargeIndepConnection] : ExistsGoodThickening := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS E hE hW
  exact GoodRegionSelection.exists_thickening_chosen_of_solutionsAvoidDomainBoundary hB hS hE hW

instance instFactExistsAdmissibleThickening
    [Fact ThickenedSolutionAPrioriBound] [Fact ExistsLargeShift] [Fact WordValuesUniformlyBounded] [Fact ExistsFiniteSurjectiveWords] [Fact ExistsSolutionFamilyLimit]
    [Fact TrueSolutionsCorrespond] [Fact ThickeningSurjectiveOfSubset] [Fact LinearizationMapsSections] [Fact LinearizedSurjectivityIsOpen] [Fact BlockwiseSurjectiveIsOpen] [Fact StabilizerActsTriviallyIsOpen]
    [Fact CurvatureEnergyBound] [Fact HasSmoothSectionCalculus] [Fact AtlasPropertiesHold] [Fact HasAssociatedBundleCocycles] [Fact TopologicalChargeIndepConnection] : Fact ExistsGoodThickening :=
  ⟨exists_thickening_chosen⟩

end MonopoleEquations
