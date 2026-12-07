import MonopoleEquations.SectionSpacesAndFibreAlgebras.ChartVolumeDensity
open scoped Topology ContDiff Manifold
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace ChartIntegral

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
  [MeasurableSpace X] [BorelSpace X] [T2Space X]

theorem setIntegral_chart_symm_image (G : OrthonormalFrameMetric 𝒜) {a : Fin 𝒜.numCharts}
    (hM : G.frameVolumeMeasure.restrict (𝒜.chart a).source = Measure.map (𝒜.chart a).symm
      ((volume.restrict (𝒜.chartTarget a)).withDensity fun x => ENNReal.ofReal ((G.frame a).volumeDensity x)))
    {L : Set RealFourSpace} (hL : IsCompact L) (hLU : L ⊆ 𝒜.chartTarget a) {g : X → ℝ} (hg : Continuous g) :
    ∫ p in (𝒜.chart a).symm '' L, g p ∂G.frameVolumeMeasure = ∫ x in L, g ((𝒜.chart a).symm x) * (G.frame a).volumeDensity x := by
  have hae : AEMeasurable (𝒜.chart a).symm
      ((volume.restrict L).withDensity fun x => ENNReal.ofReal ((G.frame a).volumeDensity x)) :=
    (((𝒜.chart a).continuousOn_symm.mono hLU).aemeasurable hL.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hd : AEMeasurable (fun x => ENNReal.ofReal ((G.frame a).volumeDensity x)) (volume.restrict L) :=
    (((continuousOn_volumeDensity (G.frame_isSmoothOn a)).mono hLU).aemeasurable hL.measurableSet).ennreal_ofReal
  rw [restrict_volume_chart_symm_image G hM hL hLU, integral_map hae hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hd
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext x
  rw [ENNReal.toReal_ofReal (volumeDensity_nonneg _ _), smul_eq_mul, mul_comm]

theorem volume_chart_symm_image_lt_top (G : OrthonormalFrameMetric 𝒜) {a : Fin 𝒜.numCharts}
    (hM : G.frameVolumeMeasure.restrict (𝒜.chart a).source = Measure.map (𝒜.chart a).symm
      ((volume.restrict (𝒜.chartTarget a)).withDensity fun x => ENNReal.ofReal ((G.frame a).volumeDensity x)))
    {L : Set RealFourSpace} (hL : IsCompact L) (hLU : L ⊆ 𝒜.chartTarget a) :
    G.frameVolumeMeasure ((𝒜.chart a).symm '' L) < ⊤ := by
  have hae : AEMeasurable (𝒜.chart a).symm
      ((volume.restrict L).withDensity fun x => ENNReal.ofReal ((G.frame a).volumeDensity x)) :=
    (((𝒜.chart a).continuousOn_symm.mono hLU).aemeasurable hL.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [← Measure.restrict_apply_univ, restrict_volume_chart_symm_image G hM hL hLU,
    Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact (((continuousOn_volumeDensity (G.frame_isSmoothOn a)).mono hLU).integrableOn_compact hL).lintegral_lt_top

end ChartIntegral
end MonopoleEquations
