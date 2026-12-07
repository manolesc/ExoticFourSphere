import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryInCoordinates
import MonopoleEquations.ConnectionsAndCurvature.CurvatureIdentities
open scoped RealInnerProductSpace ContDiff Manifold Topology ENNReal
open Set MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace MetricAtlasIndependence

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]

theorem measurableSet_target_inter_preimage_symm [MeasurableSpace X] [BorelSpace X] (e : OpenPartialHomeomorph X RealFourSpace) {S : Set X}
    (hS : MeasurableSet S) : MeasurableSet (e.target ∩ e.symm ⁻¹' S) := by
  have hT : MeasurableSet e.target := e.open_target.measurableSet
  have hc : Continuous (fun x : e.target => e.symm x) :=
    e.continuousOn_symm.domRestrict
  have hm : MeasurableSet ((fun x : e.target => e.symm x) ⁻¹' S) := hc.measurable hS
  have := MeasurableSet.subtype_image hT hm
  convert this using 1
  ext x
  constructor
  · rintro ⟨hx, hxS⟩; exact ⟨⟨x, hx⟩, hxS, rfl⟩
  · rintro ⟨⟨y, hy⟩, hyS, rfl⟩; exact ⟨hy, hyS⟩

theorem aemeasurable_chart_symm_withDensity [MeasurableSpace X] [BorelSpace X] (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) (f : RealFourSpace → ℝ) :
    AEMeasurable (𝒜.chart a).symm ((volume.restrict (𝒜.chartTarget a)).withDensity fun x => ENNReal.ofReal (f x)) :=
  (((𝒜.chart a).continuousOn_symm).aemeasurable (𝒜.chart a).open_target.measurableSet).mono_ac
    (withDensity_absolutelyContinuous _ _)

theorem image_mapInCoords_eq {𝒜 𝒜' : FiniteAtlas X} (a : Fin 𝒜.numCharts) (b : Fin 𝒜'.numCharts) (S : Set X) :
    𝒜.mapInCoords 𝒜' id a b '' (𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' (S ∩ (𝒜'.chart b).source)) =
      (𝒜'.chart b).symm ⁻¹' (S ∩ (𝒜.chart a).source) ∩ 𝒜'.chartTarget b := by
  ext y
  constructor
  · rintro ⟨x, ⟨hxU, hxS, hxb⟩, rfl⟩
    simp only [FiniteAtlas.mapInCoords, Function.comp_apply, id]
    refine ⟨?_, (𝒜'.chart b).map_source hxb⟩
    rw [mem_preimage, (𝒜'.chart b).left_inv hxb]
    exact ⟨hxS, (𝒜.chart a).map_target hxU⟩
  · rintro ⟨⟨hyS, hya⟩, hyU⟩
    refine ⟨𝒜.chart a ((𝒜'.chart b).symm y), ⟨(𝒜.chart a).map_source hya, ?_⟩, ?_⟩
    · rw [mem_preimage, (𝒜.chart a).left_inv hya]; exact ⟨hyS, (𝒜'.chart b).map_target hyU⟩
    · simp only [FiniteAtlas.mapInCoords, Function.comp_apply, id]
      rw [(𝒜.chart a).left_inv hya]; exact (𝒜'.chart b).right_inv hyU

theorem restrict_map_volumeDensity_eq_of_metricInner_eq [Fact LocalIsometryNaturality] [MeasurableSpace X] [BorelSpace X] {𝒜 𝒜' : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜)
    (G' : OrthonormalFrameMetric 𝒜') (hip : G.metricInner = G'.metricInner) (a : Fin 𝒜.numCharts) (b : Fin 𝒜'.numCharts) :
    (Measure.map (𝒜.chart a).symm ((volume.restrict (𝒜.chartTarget a)).withDensity
      fun x => ENNReal.ofReal ((G.frame a).volumeDensity x))).restrict (𝒜'.chart b).source =
    (Measure.map (𝒜'.chart b).symm ((volume.restrict (𝒜'.chartTarget b)).withDensity
      fun x => ENNReal.ofReal ((G'.frame b).volumeDensity x))).restrict (𝒜.chart a).source := by
  refine Measure.ext fun S hS => ?_
  have hUa : MeasurableSet (𝒜.chartTarget a) := (𝒜.chart a).open_target.measurableSet
  have hUb : MeasurableSet (𝒜'.chartTarget b) := (𝒜'.chart b).open_target.measurableSet
  rw [Measure.restrict_apply hS, Measure.restrict_apply hS,
    Measure.map_apply_of_aemeasurable (aemeasurable_chart_symm_withDensity 𝒜 a _)
      (hS.inter (𝒜'.chart b).open_source.measurableSet),
    Measure.map_apply_of_aemeasurable (aemeasurable_chart_symm_withDensity 𝒜' b _)
      (hS.inter (𝒜.chart a).open_source.measurableSet),
    withDensity_apply' _ _, withDensity_apply' _ _, Measure.restrict_restrict' hUa,
    Measure.restrict_restrict' hUb, ← image_mapInCoords_eq a b S]
  set T := 𝒜.chartTarget a ∩ (𝒜.chart a).symm ⁻¹' (S ∩ (𝒜'.chart b).source) with hTdef
  have hT : MeasurableSet T := measurableSet_target_inter_preimage_symm _ (hS.inter (𝒜'.chart b).open_source.measurableSet)
  have hTov : T ⊆ 𝒜.mapOverlap 𝒜' id Set.univ a b := fun x hx => ⟨hx.1, trivial, hx.2.2⟩
  have I := isLocalIsometry_mapInCoords_of_metricInner_eq G G' hip a b
  have hov := isOpen_mapOverlap (𝒜 := 𝒜) (𝒜' := 𝒜') a b
  have hd : ∀ x ∈ T, HasFDerivWithinAt (𝒜.mapInCoords 𝒜' id a b) (fderiv ℝ (𝒜.mapInCoords 𝒜' id a b) x) T x :=
    fun x hx => ((I.contDiffOn.differentiableOn (by simp)).differentiableAt
      (hov.mem_nhds (hTov hx))).hasFDerivAt.hasFDerivWithinAt
  have hinj : Set.InjOn (𝒜.mapInCoords 𝒜' id a b) T := by
    intro x hx y hy hxy
    simp only [FiniteAtlas.mapInCoords, Function.comp_apply, id] at hxy
    have h1 := (𝒜'.chart b).injOn hx.2.2 hy.2.2 hxy
    exact (𝒜.chart a).symm.injOn (show x ∈ (𝒜.chart a).symm.source from hx.1)
      (show y ∈ (𝒜.chart a).symm.source from hy.1) h1
  rw [show (𝒜.chart a).symm ⁻¹' (S ∩ (𝒜'.chart b).source) ∩ 𝒜.chartTarget a = T from inter_comm _ _,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hT hd hinj]
  refine setLIntegral_congr_fun hT ?_
  intro x hx
  beta_reduce
  rw [(Fact.out : LocalIsometryNaturality).volumeDensity_eq I x (hTov hx), ENNReal.ofReal_mul (abs_nonneg _)]

theorem volume_eq_of_metricInner_eq [Fact LocalIsometryNaturality] [Fact VolumeRestrictChartEq] [T2Space X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {𝒜 𝒜' : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) (G' : OrthonormalFrameMetric 𝒜') (hip : G.metricInner = G'.metricInner) :
    G.frameVolumeMeasure = G'.frameVolumeMeasure := by
  have hcov' : ⋃ b, (𝒜'.chart b).source = univ :=
    eq_univ_of_forall fun p => mem_iUnion.2 (𝒜'.exists_mem_chart_source p)
  have hcov : ⋃ a, (𝒜.chart a).source = univ :=
    eq_univ_of_forall fun p => mem_iUnion.2 (𝒜.exists_mem_chart_source p)
  refine (Measure.ext_iff_of_iUnion_eq_univ hcov').2 fun b => ?_
  refine (Measure.ext_iff_of_iUnion_eq_univ hcov).2 fun a => ?_
  have hM : VolumeRestrictChartEq := @Fact.out VolumeRestrictChartEq _
  have hMa := hM G a
  have hvolRestrict := hM G' b
  rw [Measure.restrict_comm (𝒜.chart a).open_source.measurableSet, hMa, hvolRestrict,
    restrict_map_volumeDensity_eq_of_metricInner_eq G G' hip a b]

theorem globalize_scalarCurvature_eq_of_metricInner_eq [Fact NaturalUnderLocalIsometry] {𝒜 𝒜' : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) (G' : OrthonormalFrameMetric 𝒜') (hip : G.metricInner = G'.metricInner) :
    𝒜.globalize G.scalarCurvature = 𝒜'.globalize G'.scalarCurvature := by
  funext p
  have ha : p ∈ (𝒜.chart (𝒜.chartIndex p)).source := (𝒜.exists_mem_chart_source p).choose_spec
  have hb : p ∈ (𝒜'.chart (𝒜'.chartIndex p)).source := (𝒜'.exists_mem_chart_source p).choose_spec
  have hx : 𝒜.chart (𝒜.chartIndex p) p ∈ 𝒜.mapOverlap 𝒜' id Set.univ (𝒜.chartIndex p) (𝒜'.chartIndex p) := by
    refine ⟨(𝒜.chart _).map_source ha, ?_⟩
    show (𝒜.chart (𝒜.chartIndex p)).symm (𝒜.chart (𝒜.chartIndex p) p) ∈ Set.univ ∩ id ⁻¹' (𝒜'.chart (𝒜'.chartIndex p)).source
    rw [(𝒜.chart _).left_inv ha]; exact ⟨trivial, hb⟩
  have h := ((Fact.out : NaturalUnderLocalIsometry).curvatureAsTensor_eq_and_scalarCurvature_eq (isLocalIsometry_mapInCoords_of_metricInner_eq G G' hip _ _) _ hx).2
  have hψ : 𝒜.mapInCoords 𝒜' id (𝒜.chartIndex p) (𝒜'.chartIndex p) (𝒜.chart (𝒜.chartIndex p) p) = 𝒜'.chart (𝒜'.chartIndex p) p := by
    simp only [FiniteAtlas.mapInCoords, Function.comp_apply, id, (𝒜.chart _).left_inv ha]
  unfold FiniteAtlas.globalize OrthonormalFrameMetric.scalarCurvature
  rw [h, hψ]

end MetricAtlasIndependence
end MonopoleEquations
