import MonopoleEquations.RoundFourSphere.RoundSpherePotentials
open scoped ContDiff Topology RealInnerProductSpace Quaternion Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace RoundSphereClutching

theorem volumeDensity_stereographicSphere (x : RealFourSpace) : Frame.stereographicSphere.volumeDensity x = (roundConformalFactor x ^ 4)⁻¹ := by
  rw [stereographicSphere_eq_conformalRescale_flat, metricConformalChange.volumeDensity_conformalRescale, Frame.volumeDensity_flat, mul_one]

section
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {T : InversionChartPair X}

theorem mem_atlasChart_target (T : InversionChartPair X) (a : Fin T.toFiniteAtlas.numCharts) (y : RealFourSpace) : y ∈ (T.toFiniteAtlas.chart a).target := by
  rw [show (T.toFiniteAtlas.chart a).target = univ from T.chart_target_eq_univ a]; trivial

theorem measurableEmbedding_chart_symm (T : InversionChartPair X) (a : Fin T.toFiniteAtlas.numCharts) : MeasurableEmbedding ((T.toFiniteAtlas.chart a).symm : RealFourSpace → X) :=
  ((T.toFiniteAtlas.chart a).symm.isOpenEmbedding (by
    rw [OpenPartialHomeomorph.symm_source]; exact T.chart_target_eq_univ a)).measurableEmbedding

theorem globalize_originChart_symm_apply (f : T.toFiniteAtlas.LocalFamily ℝ) (hf : T.toFiniteAtlas.IsCompatible f) (y : RealFourSpace) :
    T.toFiniteAtlas.globalize f ((T.toFiniteAtlas.chart T.originChartIndex).symm y) = f T.originChartIndex y := by
  unfold FiniteAtlas.globalize
  have hp : (T.toFiniteAtlas.chart T.originChartIndex).symm y ∈ (T.toFiniteAtlas.chart (T.toFiniteAtlas.chartIndex ((T.toFiniteAtlas.chart T.originChartIndex).symm y))).source :=
    (T.toFiniteAtlas.exists_mem_chart_source _).choose_spec
  rcases eq_originChartIndex_or_eq_infinityChartIndex T (T.toFiniteAtlas.chartIndex ((T.toFiniteAtlas.chart T.originChartIndex).symm y)) with h | h
  · rw [h]; rw [(T.toFiniteAtlas.chart T.originChartIndex).right_inv (mem_atlasChart_target T _ y)]
  · rw [h] at hp ⊢
    exact (hf T.originChartIndex T.infinityChartIndex y ⟨mem_atlasChart_target T _ y, hp⟩).symm

theorem volume_compl_originChart_source_eq_zero (G : OrthonormalFrameMetric T.toFiniteAtlas) : G.frameVolumeMeasure ((T.toFiniteAtlas.chart T.originChartIndex).source)ᶜ = 0 := by
  have hMC := @Fact.out VolumeRestrictChartEq _
  have hsub : ((T.toFiniteAtlas.chart T.originChartIndex).source)ᶜ ⊆ {(T.toFiniteAtlas.chart T.infinityChartIndex).symm 0} := by
    intro q hq
    obtain ⟨a, ha⟩ := T.exists_mem_chart_source q
    rcases eq_originChartIndex_or_eq_infinityChartIndex T a with rfl | rfl
    · exact absurd ha hq
    · have hq' : (T.toFiniteAtlas.chart T.infinityChartIndex).symm (T.toFiniteAtlas.chart T.infinityChartIndex q) = q := (T.toFiniteAtlas.chart T.infinityChartIndex).left_inv ha
      by_cases hy : T.toFiniteAtlas.chart T.infinityChartIndex q = 0
      · rw [Set.mem_singleton_iff, ← hq', hy]
      · exfalso; apply hq
        rw [← hq']
        exact (T.symm_mem_source_iff_ne_zero 1 0 (by decide) _).2 hy
  refine measure_mono_null hsub ?_
  have hp1 : (T.toFiniteAtlas.chart T.infinityChartIndex).symm 0 ∈ (T.toFiniteAtlas.chart T.infinityChartIndex).source :=
    (T.toFiniteAtlas.chart T.infinityChartIndex).map_target (mem_atlasChart_target T _ 0)
  have h1 : G.frameVolumeMeasure {(T.toFiniteAtlas.chart T.infinityChartIndex).symm 0} =
      (G.frameVolumeMeasure.restrict (T.toFiniteAtlas.chart T.infinityChartIndex).source) {(T.toFiniteAtlas.chart T.infinityChartIndex).symm 0} := by
    rw [Measure.restrict_apply (measurableSet_singleton _), Set.inter_eq_left.2 (Set.singleton_subset_iff.2 hp1)]
  rw [h1, hMC G T.infinityChartIndex, Measure.map_apply (measurableEmbedding_chart_symm T T.infinityChartIndex).measurable (measurableSet_singleton _)]
  have hpre : (T.toFiniteAtlas.chart T.infinityChartIndex).symm ⁻¹' {(T.toFiniteAtlas.chart T.infinityChartIndex).symm 0} = {0} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      have := congrArg (T.toFiniteAtlas.chart T.infinityChartIndex) h
      rwa [(T.toFiniteAtlas.chart T.infinityChartIndex).right_inv (mem_atlasChart_target T _ y), (T.toFiniteAtlas.chart T.infinityChartIndex).right_inv (mem_atlasChart_target T _ 0)] at this
    · intro h; rw [h]
  rw [hpre]
  refine withDensity_absolutelyContinuous _ _ ?_
  rw [Measure.restrict_apply (measurableSet_singleton 0)]
  exact measure_mono_null Set.inter_subset_left (measure_singleton 0)

theorem integrable_and_integral_eq_originChart (G : OrthonormalFrameMetric T.toFiniteAtlas) (he : G.frame T.originChartIndex = Frame.stereographicSphere) (f : T.toFiniteAtlas.LocalFamily ℝ) (hf : T.toFiniteAtlas.IsContinuous f) :
    Integrable (fun y => f T.originChartIndex y * (roundConformalFactor y ^ 4)⁻¹) ∧ G.integral f = ∫ y, f T.originChartIndex y * (roundConformalFactor y ^ 4)⁻¹ := by
  have hMC := @Fact.out VolumeRestrictChartEq _
  have hMA : G.IntegralProperties := (@Fact.out IntegralPropertiesHold _) G
  have hμ : G.frameVolumeMeasure = Measure.map (T.toFiniteAtlas.chart T.originChartIndex).symm
      ((volume : Measure RealFourSpace).withDensity fun x => ENNReal.ofReal ((roundConformalFactor x ^ 4)⁻¹)) := by
    have hae : ∀ᵐ p ∂G.frameVolumeMeasure, p ∈ (T.toFiniteAtlas.chart T.originChartIndex).source := by
      rw [ae_iff]; exact volume_compl_originChart_source_eq_zero G
    rw [← Measure.restrict_eq_self_of_ae_mem hae, hMC G T.originChartIndex]
    simp only [chartTarget_eq_univ, Measure.restrict_univ, he, volumeDensity_stereographicSphere]
  have hd : Measurable (fun x : RealFourSpace => ENNReal.ofReal ((roundConformalFactor x ^ 4)⁻¹)) :=
    ENNReal.measurable_ofReal.comp
      ((contDiff_roundConformalFactor.continuous.pow 4).inv₀ (fun x => pow_ne_zero 4 (roundConformalFactor_ne_zero x))).measurable
  have hlt : ∀ᵐ x ∂(volume : Measure RealFourSpace), ENNReal.ofReal ((roundConformalFactor x ^ 4)⁻¹) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hg : ∀ y, T.toFiniteAtlas.globalize f ((T.toFiniteAtlas.chart T.originChartIndex).symm y) = f T.originChartIndex y := globalize_originChart_symm_apply f hf.1
  have htr : ∀ x : RealFourSpace, (ENNReal.ofReal ((roundConformalFactor x ^ 4)⁻¹)).toReal • T.toFiniteAtlas.globalize f ((T.toFiniteAtlas.chart T.originChartIndex).symm x) =
      f T.originChartIndex x * (roundConformalFactor x ^ 4)⁻¹ := fun x => by
    rw [ENNReal.toReal_ofReal (inv_nonneg.2 (pow_nonneg (roundConformalFactor_pos x).le 4)), smul_eq_mul, mul_comm, hg]
  have hI := hMA.integrable_globalize hf
  rw [hμ, (measurableEmbedding_chart_symm T T.originChartIndex).integrable_map_iff, integrable_withDensity_iff_integrable_smul' hd hlt] at hI
  refine ⟨hI.congr (Filter.Eventually.of_forall fun x => htr x), ?_⟩
  unfold OrthonormalFrameMetric.integral
  rw [hμ, (measurableEmbedding_chart_symm T T.originChartIndex).integral_map, integral_withDensity_eq_integral_toReal_smul hd hlt]
  exact congrArg _ (funext htr)
end

end RoundSphereClutching
end MonopoleEquations
