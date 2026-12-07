import MonopoleEquations.SectionSpacesAndFibreAlgebras.AtlasJetNormScale
import MonopoleEquations.ConnectionsAndCurvature.AdmissibleAtlas
open scoped Topology ContDiff Manifold
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations
namespace ChartIntegral

theorem det_ne_zero_of_smoothOn {e : Frame} {U : Set RealFourSpace} (h : e.IsSmoothOn U) {x : RealFourSpace} (hx : x ∈ U) :
    (e x).det ≠ 0 := by
  obtain ⟨E, hE⟩ := h.isInvertible x hx
  rw [← hE]
  exact (LinearEquiv.isUnit_det' E.toLinearEquiv).ne_zero

theorem volumeDensity_nonneg (e : Frame) (x : RealFourSpace) : 0 ≤ e.volumeDensity x := inv_nonneg.2 (abs_nonneg _)

theorem continuousOn_volumeDensity {e : Frame} {U : Set RealFourSpace} (h : e.IsSmoothOn U) : ContinuousOn e.volumeDensity U := by
  have hc : ContinuousOn (fun x => (e x).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn h.contDiffOn.continuousOn
  exact hc.abs.inv₀ fun x hx => abs_ne_zero.2 (det_ne_zero_of_smoothOn h hx)

theorem exists_volumeDensity_le_of_isCompact {e : Frame} {U K : Set RealFourSpace} (h : e.IsSmoothOn U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ M, ∀ x ∈ K, e.volumeDensity x ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((continuousOn_volumeDensity h).mono hKU)
  exact ⟨M, fun x hx => (Real.le_norm_self _).trans (hM x hx)⟩

theorem exists_one_le_mul_volumeDensity_of_isCompact {e : Frame} {U K : Set RealFourSpace} (h : e.IsSmoothOn U) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ B, 0 < B ∧ ∀ x ∈ K, 1 ≤ B * e.volumeDensity x := by
  have hc : ContinuousOn (fun x => (e x).det) K :=
    ContinuousLinearMap.continuous_det.comp_continuousOn (h.contDiffOn.continuousOn.mono hKU)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨|M| + 1, by positivity, fun x hx => ?_⟩
  have hd : 0 < |(e x).det| := abs_pos.2 (det_ne_zero_of_smoothOn h (hKU hx))
  have h1 : |(e x).det| ≤ |M| + 1 := by
    have := hM x hx
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self M]
  show 1 ≤ (|M| + 1) * |(e x).det|⁻¹
  rw [← div_eq_mul_inv, one_le_div hd]
  exact h1

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

theorem globalize_eq_of_mem_chart_source {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsCompatible f) {a : Fin 𝒜.numCharts} {p : X}
    (hp : p ∈ (𝒜.chart a).source) : 𝒜.globalize f p = f a (𝒜.chart a p) := by
  have hb : p ∈ (𝒜.chart (𝒜.chartIndex p)).source := (𝒜.exists_mem_chart_source p).choose_spec
  have hx : 𝒜.chart (𝒜.chartIndex p) p ∈ 𝒜.overlap (𝒜.chartIndex p) a :=
    ⟨(𝒜.chart _).map_source hb, by rw [Set.mem_preimage, (𝒜.chart _).left_inv hb]; exact hp⟩
  have := hf (𝒜.chartIndex p) a _ hx
  simp only [FiniteAtlas.transition, Function.comp_apply, (𝒜.chart _).left_inv hb] at this
  exact this

theorem globalize_chart_symm_apply {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsCompatible f) {a : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget a) :
    𝒜.globalize f ((𝒜.chart a).symm x) = f a x := by
  rw [globalize_eq_of_mem_chart_source hf ((𝒜.chart a).map_target hx), (𝒜.chart a).right_inv hx]

theorem continuous_globalize {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsCompatible f) (hc : ∀ a, ContinuousOn (f a) (𝒜.chartTarget a)) :
    Continuous (𝒜.globalize f) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨a, ha⟩ := 𝒜.exists_mem_chart_source p
  have h1 : ContinuousOn (fun q => f a (𝒜.chart a q)) (𝒜.chart a).source :=
    (hc a).comp (𝒜.chart a).continuousOn (𝒜.chart a).mapsTo
  refine (h1.continuousAt ((𝒜.chart a).open_source.mem_nhds ha)).congr ?_
  exact Filter.eventuallyEq_of_mem ((𝒜.chart a).open_source.mem_nhds ha) fun q hq => (globalize_eq_of_mem_chart_source hf hq).symm

variable [MeasurableSpace X] [BorelSpace X] [T2Space X]

theorem measurableSet_chart_symm_image {a : Fin 𝒜.numCharts} {L : Set RealFourSpace} (hL : IsCompact L) (hLU : L ⊆ 𝒜.chartTarget a) :
    MeasurableSet ((𝒜.chart a).symm '' L) :=
  (hL.image_of_continuousOn ((𝒜.chart a).continuousOn_symm.mono hLU)).measurableSet

theorem restrict_volume_chart_symm_image (G : OrthonormalFrameMetric 𝒜) {a : Fin 𝒜.numCharts}
    (hM : G.frameVolumeMeasure.restrict (𝒜.chart a).source = Measure.map (𝒜.chart a).symm
      ((volume.restrict (𝒜.chartTarget a)).withDensity fun x => ENNReal.ofReal ((G.frame a).volumeDensity x)))
    {L : Set RealFourSpace} (hL : IsCompact L) (hLU : L ⊆ 𝒜.chartTarget a) :
    G.frameVolumeMeasure.restrict ((𝒜.chart a).symm '' L) = Measure.map (𝒜.chart a).symm
      ((volume.restrict L).withDensity fun x => ENNReal.ofReal ((G.frame a).volumeDensity x)) := by
  have hSs : (𝒜.chart a).symm '' L ⊆ (𝒜.chart a).source := by
    rintro _ ⟨y, hy, rfl⟩; exact (𝒜.chart a).map_target (hLU hy)
  have hUm : MeasurableSet (𝒜.chartTarget a) := (𝒜.chart a).open_target.measurableSet
  have hae1 : AEMeasurable (𝒜.chart a).symm
      ((volume.restrict (𝒜.chartTarget a)).withDensity fun x => ENNReal.ofReal ((G.frame a).volumeDensity x)) :=
    ((𝒜.chart a).continuousOn_symm.aemeasurable hUm).mono_ac (withDensity_absolutelyContinuous _ _)
  have hae2 : AEMeasurable (𝒜.chart a).symm
      ((volume.restrict L).withDensity fun x => ENNReal.ofReal ((G.frame a).volumeDensity x)) :=
    (((𝒜.chart a).continuousOn_symm.mono hLU).aemeasurable hL.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [← Measure.restrict_restrict_of_subset hSs, hM]
  ext T hT
  rw [Measure.restrict_apply hT, Measure.map_apply_of_aemeasurable hae1 (hT.inter (measurableSet_chart_symm_image hL hLU)),
    Measure.map_apply_of_aemeasurable hae2 hT, withDensity_apply' _ _, withDensity_apply' _ _,
    Measure.restrict_restrict' hUm, Measure.restrict_restrict' hL.measurableSet]
  have hset : (𝒜.chart a).symm ⁻¹' (T ∩ (𝒜.chart a).symm '' L) ∩ 𝒜.chartTarget a = (𝒜.chart a).symm ⁻¹' T ∩ L := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_image]
    constructor
    · rintro ⟨⟨hxT, y, hyL, hy⟩, hxU⟩
      have : y = x := by
        rw [← (𝒜.chart a).right_inv (hLU hyL), hy, (𝒜.chart a).right_inv hxU]
      exact ⟨hxT, this ▸ hyL⟩
    · rintro ⟨hxT, hxL⟩
      exact ⟨⟨hxT, x, hxL, rfl⟩, hLU hxL⟩
  rw [hset]

end ChartIntegral
end MonopoleEquations
