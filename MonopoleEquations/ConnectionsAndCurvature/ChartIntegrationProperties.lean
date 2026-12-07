import MonopoleEquations.ConnectionsAndCurvature.ChartMeasure
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory
noncomputable section
namespace MonopoleEquations
namespace ChartMeasureIntegration

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜)

theorem chart_chartIndex_self_mem_chartTarget (p : X) : 𝒜.chart (𝒜.chartIndex p) p ∈ 𝒜.chartTarget (𝒜.chartIndex p) :=
  (𝒜.chart _).map_source (𝒜.exists_mem_chart_source p).choose_spec

theorem integrable_of_continuous [Fact AtlasPropertiesHold] [Fact VolumeRestrictChartEq] {h : X → ℝ} (hh : Continuous h) :
    Integrable h G.frameVolumeMeasure := by
  have := isFiniteMeasure_volume G
  exact hh.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)

theorem integral_eq_sum_partitionOfUnity [Fact AtlasPropertiesHold] [Fact VolumeRestrictChartEq] {χ : Fin 𝒜.numCharts → X → ℝ} (hχ : 𝒜.IsPartitionOfUnity χ)
    {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) :
    G.integral f = ∑ a, ∫ x in 𝒜.chartTarget a, χ a ((𝒜.chart a).symm x) * f a x * (G.frame a).volumeDensity x := by
  have hg := (atlas_isAdmissible (𝒜 := 𝒜)).continuous_globalize hf
  have hc : ∀ a, Continuous (χ a) := fun a => (hχ.contMDiff a).continuous
  have e1 : ∫ p, 𝒜.globalize f p ∂G.frameVolumeMeasure = ∫ p, ∑ a, χ a p * 𝒜.globalize f p ∂G.frameVolumeMeasure := by
    congr 1; funext p; rw [← Finset.sum_mul, hχ.sum_eq_one p, one_mul]
  have hi : ∀ a ∈ (Finset.univ : Finset (Fin 𝒜.numCharts)),
      Integrable (fun p => χ a p * 𝒜.globalize f p) G.frameVolumeMeasure := fun a _ => integrable_of_continuous G ((hc a).mul hg)
  unfold OrthonormalFrameMetric.integral
  rw [e1, integral_finset_sum _ hi]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_eq_setIntegral_chartTarget_of_tsupport_subset G a (f := fun p => χ a p * 𝒜.globalize f p) ((hc a).mul hg) ((tsupport_mul_subset_left).trans (hχ.tsupport_subset a))]
  refine setIntegral_congr_fun (measurableSet_chartTarget a) fun x hx => ?_
  simp only [(atlas_isAdmissible (𝒜 := 𝒜)).globalize_chart_symm hf.1 a x hx]

theorem integral_eq_setIntegral_chart_of_support_subset [Fact AtlasPropertiesHold] [Fact VolumeRestrictChartEq] (a : Fin 𝒜.numCharts) {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f)
    {K : Set RealFourSpace} (hK : IsCompact K) (hKU : K ⊆ 𝒜.chartTarget a)
    (h0 : ∀ p, p ∉ (𝒜.chart a).symm '' K → 𝒜.globalize f p = 0) :
    G.integral f = ∫ x in 𝒜.chartTarget a, f a x * (G.frame a).volumeDensity x := by
  have hg := (atlas_isAdmissible (𝒜 := 𝒜)).continuous_globalize hf
  have hS : IsCompact ((𝒜.chart a).symm '' K) :=
    hK.image_of_continuousOn ((𝒜.chart a).continuousOn_symm.mono hKU)
  have hsupp : tsupport (𝒜.globalize f) ⊆ (𝒜.chart a).source := by
    refine (closure_minimal (fun p hp => ?_) hS.isClosed).trans ?_
    · by_contra h; exact hp (h0 p h)
    · rintro _ ⟨x, hx, rfl⟩; exact (𝒜.chart a).map_target (hKU hx)
  unfold OrthonormalFrameMetric.integral
  rw [integral_eq_setIntegral_chartTarget_of_tsupport_subset G a hg hsupp]
  exact setIntegral_congr_fun (measurableSet_chartTarget a) fun x hx => by
    simp only [(atlas_isAdmissible (𝒜 := 𝒜)).globalize_chart_symm hf.1 a x hx]

theorem eq_zero_of_nonneg_of_integral_nonpos [Fact AtlasPropertiesHold] [Fact VolumeRestrictChartEq] {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f)
    (h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 ≤ f a x) (hle : G.integral f ≤ 0) : ∀ a, ∀ x ∈ 𝒜.chartTarget a, f a x = 0 := by
  have := isOpenPosMeasure_volume G
  have hg := (atlas_isAdmissible (𝒜 := 𝒜)).continuous_globalize hf
  have hnn : 0 ≤ 𝒜.globalize f := fun p => h0 _ _ (chart_chartIndex_self_mem_chartTarget p)
  have hint : ∫ p, 𝒜.globalize f p ∂G.frameVolumeMeasure = 0 := le_antisymm hle (integral_nonneg hnn)
  rw [integral_eq_zero_iff_of_nonneg hnn (integrable_of_continuous G hg)] at hint
  have h1 := (hg.ae_eq_iff_eq G.frameVolumeMeasure continuous_zero).1 hint
  intro a x hx
  rw [← (atlas_isAdmissible (𝒜 := 𝒜)).globalize_chart_symm hf.1 a x hx, h1]; rfl

theorem sq_integral_mul_le_mul_integral_sq [Fact AtlasPropertiesHold] [Fact VolumeRestrictChartEq] {F H : X → ℝ} (cF : Continuous F) (cH : Continuous H) :
    (∫ p, F p * H p ∂G.frameVolumeMeasure) ^ 2 ≤ (∫ p, F p ^ 2 ∂G.frameVolumeMeasure) * ∫ p, H p ^ 2 ∂G.frameVolumeMeasure := by
  have iHH : Integrable (fun p => H p ^ 2) G.frameVolumeMeasure := integrable_of_continuous G (cH.pow 2)
  have iFH : Integrable (fun p => F p * H p) G.frameVolumeMeasure := integrable_of_continuous G (cF.mul cH)
  have iFF : Integrable (fun p => F p ^ 2) G.frameVolumeMeasure := integrable_of_continuous G (cF.pow 2)
  have key : ∀ t : ℝ, 0 ≤ (∫ p, H p ^ 2 ∂G.frameVolumeMeasure) * (t * t) + 2 * (∫ p, F p * H p ∂G.frameVolumeMeasure) * t +
      ∫ p, F p ^ 2 ∂G.frameVolumeMeasure := by
    intro t
    have e : ∫ p, (F p + t * H p) ^ 2 ∂G.frameVolumeMeasure = (∫ p, H p ^ 2 ∂G.frameVolumeMeasure) * (t * t) +
        2 * (∫ p, F p * H p ∂G.frameVolumeMeasure) * t + ∫ p, F p ^ 2 ∂G.frameVolumeMeasure := by
      calc ∫ p, (F p + t * H p) ^ 2 ∂G.frameVolumeMeasure
          = ∫ p, ((t * t) * H p ^ 2 + (2 * t) * (F p * H p)) + F p ^ 2 ∂G.frameVolumeMeasure := by
            congr 1; funext p; ring
        _ = _ := by
          have j2 : Integrable (fun p => t * t * H p ^ 2) G.frameVolumeMeasure := iHH.const_mul _
          have j3 : Integrable (fun p => 2 * t * (F p * H p)) G.frameVolumeMeasure := iFH.const_mul _
          have j1 : Integrable (fun p => t * t * H p ^ 2 + 2 * t * (F p * H p)) G.frameVolumeMeasure := j2.add j3
          rw [integral_add j1 iFF, integral_add j2 j3, integral_const_mul, integral_const_mul]
          ring
    rw [← e]; exact integral_nonneg fun p => sq_nonneg _
  have h := discrim_le_zero key
  unfold discrim at h
  nlinarith [h]

end ChartMeasureIntegration

open ChartMeasureIntegration in
theorem integralProperties_of_measurableCharts [Fact AtlasPropertiesHold] [Fact VolumeRestrictChartEq] : IntegralPropertiesHold := by
  intro X _ _ _ _ _ _ _ 𝒜 G
  have A := atlas_isAdmissible (𝒜 := 𝒜)
  exact
  { isFiniteMeasure_volume := isFiniteMeasure_volume G
    isOpenPosMeasure_volume := isOpenPosMeasure_volume G
    integrable_globalize := fun hf => integrable_of_continuous G (A.continuous_globalize hf)
    integral_eq_setIntegral_chart_of_tsupport_subset := fun a _ hf hs => integral_eq_setIntegral_chartTarget_of_tsupport_subset G a hf hs
    lintegral_eq_lintegral_chart := fun a _ hf _ hS hSs => setLIntegral_eq_lintegral_chart_image G a hf hS hSs
    integral_eq_sum_partitionOfUnity := fun hχ _ hf => integral_eq_sum_partitionOfUnity G hχ hf
    int_eq_setIntegral_chart_of_isCompact := fun a _ hf _ hK hKU h0 => integral_eq_setIntegral_chart_of_support_subset G a hf hK hKU h0
    integral_congr := fun h => by unfold OrthonormalFrameMetric.integral; rw [A.globalize_congr h]
    integral_add := fun hf hg => integral_add (integrable_of_continuous G (A.continuous_globalize hf))
      (integrable_of_continuous G (A.continuous_globalize hg))
    integral_sub := fun hf hg => integral_sub (integrable_of_continuous G (A.continuous_globalize hf))
      (integrable_of_continuous G (A.continuous_globalize hg))
    integral_const_mul := fun c f => integral_const_mul c (𝒜.globalize f)
    integral_finset_sum := fun s _ h => integral_finset_sum s fun i hi =>
      integrable_of_continuous G (A.continuous_globalize (h i hi))
    integral_nonneg := fun h => integral_nonneg fun p => h _ _ (chart_chartIndex_self_mem_chartTarget p)
    integral_mono := fun hf hg h => integral_mono (integrable_of_continuous G (A.continuous_globalize hf))
      (integrable_of_continuous G (A.continuous_globalize hg)) fun p => h _ _ (chart_chartIndex_self_mem_chartTarget p)
    eq_zero_of_integral_nonpos := fun hf h0 hle => eq_zero_of_nonneg_of_integral_nonpos G hf h0 hle
    integral_mul_sq_le_mul_integral_sq := fun {f g} hf hg =>
      sq_integral_mul_le_mul_integral_sq G (F := 𝒜.globalize f) (H := 𝒜.globalize g) (A.continuous_globalize hf) (A.continuous_globalize hg) }

instance instFactIntegralPropertiesHold [Fact AtlasPropertiesHold] [Fact VolumeRestrictChartEq] : Fact IntegralPropertiesHold :=
  ⟨integralProperties_of_measurableCharts⟩

end MonopoleEquations
