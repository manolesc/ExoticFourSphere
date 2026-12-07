import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
import MonopoleEquations.ConnectionsAndCurvature.FrameStructureCoefficients
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace ChartMeasureIntegration

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜)

theorem atlas_isAdmissible [h : Fact AtlasPropertiesHold] : 𝒜.IsAdmissible := h.out 𝒜

def chartMeasure (a : Fin 𝒜.numCharts) : Measure RealFourSpace :=
  (volume.restrict (𝒜.chartTarget a)).withDensity fun x => ENNReal.ofReal ((G.frame a).volumeDensity x)

theorem volume_restrict_source_eq_map_chartMeasure [h : Fact VolumeRestrictChartEq] (a : Fin 𝒜.numCharts) :
    G.frameVolumeMeasure.restrict (𝒜.chart a).source = Measure.map (𝒜.chart a).symm (chartMeasure G a) :=
  h.out G a

theorem measurableSet_chartTarget (a : Fin 𝒜.numCharts) : MeasurableSet (𝒜.chartTarget a) := (𝒜.chart a).open_target.measurableSet

theorem continuousOn_volumeDensity (a : Fin 𝒜.numCharts) : ContinuousOn (G.frame a).volumeDensity (𝒜.chartTarget a) :=
  (G.frame_isSmoothOn a).contDiffOn_volumeDensity.continuousOn

theorem continuousOn_ofReal_volumeDensity (a : Fin 𝒜.numCharts) :
    ContinuousOn (fun x => ENNReal.ofReal ((G.frame a).volumeDensity x)) (𝒜.chartTarget a) :=
  ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_volumeDensity G a)

theorem aemeasurable_chart_symm (a : Fin 𝒜.numCharts) : AEMeasurable (𝒜.chart a).symm (chartMeasure G a) :=
  (((𝒜.chart a).continuousOn_symm).aemeasurable (measurableSet_chartTarget a)).mono_ac
    (withDensity_absolutelyContinuous _ _)

theorem measurableSet_chart_image (a : Fin 𝒜.numCharts) {S : Set X} (hS : MeasurableSet S) (hSs : S ⊆ (𝒜.chart a).source) :
    MeasurableSet (𝒜.chart a '' S) := by
  rw [(𝒜.chart a).image_eq_target_inter_inv_preimage hSs]
  have hc : Continuous ((𝒜.chart a).target.restrict (𝒜.chart a).symm) :=
    (𝒜.chart a).continuousOn_symm.restrict
  have := (𝒜.chart a).open_target.measurableSet.subtype_image (hc.measurable hS)
  convert this using 1
  ext x; constructor
  · rintro ⟨hx, h⟩; exact ⟨⟨x, hx⟩, h, rfl⟩
  · rintro ⟨⟨y, hy⟩, h, rfl⟩; exact ⟨hy, h⟩

theorem chart_image_subset_chartTarget (a : Fin 𝒜.numCharts) {S : Set X} (hSs : S ⊆ (𝒜.chart a).source) : 𝒜.chart a '' S ⊆ 𝒜.chartTarget a := by
  rintro _ ⟨p, hp, rfl⟩; exact (𝒜.chart a).map_source (hSs hp)

theorem chartMeasure_restrict_preimage_symm_eq_image (a : Fin 𝒜.numCharts) {S : Set X} (hSs : S ⊆ (𝒜.chart a).source) :
    (chartMeasure G a).restrict ((𝒜.chart a).symm ⁻¹' S) = (chartMeasure G a).restrict (𝒜.chart a '' S) := by
  have h1 : (chartMeasure G a).restrict (𝒜.chartTarget a) = chartMeasure G a := by
    unfold chartMeasure; rw [restrict_withDensity (measurableSet_chartTarget a), Measure.restrict_restrict (measurableSet_chartTarget a), Set.inter_self]
  calc (chartMeasure G a).restrict ((𝒜.chart a).symm ⁻¹' S)
        = ((chartMeasure G a).restrict (𝒜.chartTarget a)).restrict ((𝒜.chart a).symm ⁻¹' S) := by rw [h1]
    _ = (chartMeasure G a).restrict ((𝒜.chart a).symm ⁻¹' S ∩ 𝒜.chartTarget a) := Measure.restrict_restrict' (measurableSet_chartTarget a)
    _ = _ := by rw [(𝒜.chart a).image_eq_target_inter_inv_preimage hSs, Set.inter_comm]; rfl

theorem setLIntegral_eq_lintegral_chart_image [Fact VolumeRestrictChartEq] (a : Fin 𝒜.numCharts) {f : X → ℝ≥0∞} (hf : Measurable f) {S : Set X}
    (hS : MeasurableSet S) (hSs : S ⊆ (𝒜.chart a).source) :
    ∫⁻ p in S, f p ∂G.frameVolumeMeasure =
      ∫⁻ x in 𝒜.chart a '' S, f ((𝒜.chart a).symm x) * ENNReal.ofReal ((G.frame a).volumeDensity x) := by
  have hT := measurableSet_chart_image a hS hSs
  have hTU := chart_image_subset_chartTarget a hSs
  rw [← Measure.restrict_restrict_of_subset hSs, volume_restrict_source_eq_map_chartMeasure, Measure.restrict_map_of_aemeasurable
    (aemeasurable_chart_symm G a) hS, lintegral_map' hf.aemeasurable
    ((aemeasurable_chart_symm G a).mono_measure Measure.restrict_le_self), chartMeasure_restrict_preimage_symm_eq_image G a hSs]
  have h1 := ((continuousOn_ofReal_volumeDensity G a).mono hTU).aemeasurable (μ := volume) hT
  have h2 : AEMeasurable (fun x => f ((𝒜.chart a).symm x)) (volume.restrict (𝒜.chart a '' S)) :=
    hf.comp_aemeasurable (((𝒜.chart a).continuousOn_symm.mono hTU).aemeasurable hT)
  unfold chartMeasure
  rw [restrict_withDensity hT, Measure.restrict_restrict_of_subset hTU,
    lintegral_withDensity_eq_lintegral_mul₀ h1 h2]
  congr 1; funext x; exact mul_comm _ _

theorem integral_eq_setIntegral_chartTarget_of_tsupport_subset [Fact VolumeRestrictChartEq] (a : Fin 𝒜.numCharts) {f : X → ℝ} (hf : Continuous f)
    (hs : tsupport f ⊆ (𝒜.chart a).source) :
    ∫ p, f p ∂G.frameVolumeMeasure = ∫ x in 𝒜.chartTarget a, f ((𝒜.chart a).symm x) * (G.frame a).volumeDensity x := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (𝒜.chart a).source) (fun p hp => by
    by_contra h; exact hp (hs (subset_tsupport f (Function.mem_support.2 h))))]
  rw [volume_restrict_source_eq_map_chartMeasure, integral_map (aemeasurable_chart_symm G a) hf.aestronglyMeasurable]
  unfold chartMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀ ((continuousOn_ofReal_volumeDensity G a).aemeasurable (measurableSet_chartTarget a))
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (measurableSet_chartTarget a) fun x hx => ?_
  simp only [smul_eq_mul, ENNReal.toReal_ofReal ((G.frame_isSmoothOn a).volumeDensity_pos hx).le]
  ring

theorem volume_chart_symm_image_lt_top [Fact VolumeRestrictChartEq] (a : Fin 𝒜.numCharts) {K : Set RealFourSpace} (hK : IsCompact K) (hKU : K ⊆ 𝒜.chartTarget a) :
    G.frameVolumeMeasure ((𝒜.chart a).symm '' K) < ⊤ := by
  have hS : IsCompact ((𝒜.chart a).symm '' K) :=
    hK.image_of_continuousOn ((𝒜.chart a).continuousOn_symm.mono hKU)
  have hSs : (𝒜.chart a).symm '' K ⊆ (𝒜.chart a).source := by
    rintro _ ⟨x, hx, rfl⟩; exact (𝒜.chart a).map_target (hKU hx)
  have hK' : 𝒜.chart a '' ((𝒜.chart a).symm '' K) = K :=
    (𝒜.chart a).toPartialEquiv.image_symm_image_of_subset_target hKU
  rw [← setLIntegral_one, setLIntegral_eq_lintegral_chart_image G a measurable_const hS.isClosed.measurableSet hSs, hK']
  simp only [Pi.one_apply, one_mul]
  exact (ContinuousOn.integrableOn_compact hK ((continuousOn_volumeDensity G a).mono hKU)).lintegral_lt_top

theorem isFiniteMeasure_volume [Fact AtlasPropertiesHold] [Fact VolumeRestrictChartEq] : IsFiniteMeasure G.frameVolumeMeasure := by
  obtain ⟨K, hK, hcov⟩ := (atlas_isAdmissible (𝒜 := 𝒜)).exists_compact_shrinking
  refine ⟨?_⟩
  have huniv : (Set.univ : Set X) ⊆ ⋃ a, (𝒜.chart a).symm '' K a := fun p _ => by
    obtain ⟨a, hp, hk⟩ := hcov p
    exact Set.mem_iUnion.2 ⟨a, 𝒜.chart a p, interior_subset hk, (𝒜.chart a).left_inv hp⟩
  calc G.frameVolumeMeasure Set.univ ≤ G.frameVolumeMeasure (⋃ a, (𝒜.chart a).symm '' K a) := measure_mono huniv
    _ ≤ ∑ a, G.frameVolumeMeasure ((𝒜.chart a).symm '' K a) := measure_iUnion_fintype_le _ _
    _ < ⊤ := ENNReal.sum_lt_top.2 fun a _ => volume_chart_symm_image_lt_top G a (hK a).1 (hK a).2

theorem isOpenPosMeasure_volume [Fact VolumeRestrictChartEq] : G.frameVolumeMeasure.IsOpenPosMeasure := by
  refine ⟨fun V hV hne h0 => ?_⟩
  obtain ⟨p, hp⟩ := hne
  obtain ⟨a, ha⟩ := 𝒜.exists_mem_chart_source p
  have hSo : IsOpen (V ∩ (𝒜.chart a).source) := hV.inter (𝒜.chart a).open_source
  have hSs : V ∩ (𝒜.chart a).source ⊆ (𝒜.chart a).source := Set.inter_subset_right
  have hT : IsOpen (𝒜.chart a '' (V ∩ (𝒜.chart a).source)) := (𝒜.chart a).isOpen_image_of_subset_source hSo hSs
  have hTU := chart_image_subset_chartTarget a hSs
  have hμ : G.frameVolumeMeasure (V ∩ (𝒜.chart a).source) = 0 := measure_mono_null Set.inter_subset_left h0
  rw [← setLIntegral_one, setLIntegral_eq_lintegral_chart_image G a measurable_const hSo.measurableSet hSs] at hμ
  simp only [one_mul] at hμ
  rw [lintegral_eq_zero_iff' (((continuousOn_ofReal_volumeDensity G a).mono hTU).aemeasurable hT.measurableSet),
    Filter.EventuallyEq, ae_restrict_iff' hT.measurableSet] at hμ
  have hvol : volume (𝒜.chart a '' (V ∩ (𝒜.chart a).source)) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hμ] with x hx hxT
    have := hx hxT
    simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero] at this
    exact absurd this (not_le.2 ((G.frame_isSmoothOn a).volumeDensity_pos (hTU hxT)))
  exact hT.measure_ne_zero volume ⟨𝒜.chart a p, p, ⟨hp, ha⟩, rfl⟩ hvol

end ChartMeasureIntegration
end MonopoleEquations
