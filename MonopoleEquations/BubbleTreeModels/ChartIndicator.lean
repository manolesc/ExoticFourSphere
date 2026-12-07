import MonopoleEquations.BubbleTreeModels.UnitaryPairingEstimates
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SampleFunctionalBounds

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}

def chartIndicator (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) (f : RealFourSpace → ℝ) : X → ℝ := (𝒜.chart a).source.indicator fun p => f (𝒜.chart a p)

theorem chartIndicator_eq_zero_of_not_mem (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) {f : RealFourSpace → ℝ} {p : X}
    (hp : p ∉ (𝒜.chart a).symm '' tsupport f) : chartIndicator 𝒜 a f p = 0 := by
  unfold chartIndicator
  by_cases h : p ∈ (𝒜.chart a).source
  · rw [indicator_of_mem h]
    by_contra hne
    exact hp ⟨𝒜.chart a p, subset_tsupport _ hne, (𝒜.chart a).left_inv h⟩
  · rw [indicator_of_notMem h]

theorem continuous_chartIndicator (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) {f : RealFourSpace → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ 𝒜.chartTarget a) : Continuous (chartIndicator 𝒜 a f) := by
  have hK : IsCompact ((𝒜.chart a).symm '' tsupport f) :=
    hc.isCompact.image_of_continuousOn ((𝒜.chart a).continuousOn_symm.mono hs)
  have hKs : (𝒜.chart a).symm '' tsupport f ⊆ (𝒜.chart a).source := by
    rintro _ ⟨x, hx, rfl⟩; exact (𝒜.chart a).map_target (hs hx)
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : p ∈ (𝒜.chart a).source
  · have h1 : ContinuousOn (fun p => f (𝒜.chart a p)) (𝒜.chart a).source :=
      hf.comp_continuousOn (𝒜.chart a).continuousOn
    have h2 : chartIndicator 𝒜 a f =ᶠ[𝓝 p] fun p => f (𝒜.chart a p) := by
      filter_upwards [(𝒜.chart a).open_source.mem_nhds hp] with q hq
      simp [chartIndicator, indicator_of_mem hq]
    exact (h1.continuousAt ((𝒜.chart a).open_source.mem_nhds hp)).congr h2.symm
  · have hpK : p ∉ (𝒜.chart a).symm '' tsupport f := fun h => hp (hKs h)
    have h2 : chartIndicator 𝒜 a f =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hpK] with q hq
      exact chartIndicator_eq_zero_of_not_mem 𝒜 a hq
    exact continuousAt_const.congr h2.symm

theorem chartIndicator_nonneg_and_le_one (𝒜 : FiniteAtlas X) (a : Fin 𝒜.numCharts) {f : RealFourSpace → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) (p : X) :
    0 ≤ chartIndicator 𝒜 a f p ∧ chartIndicator 𝒜 a f p ≤ 1 := by
  unfold chartIndicator
  by_cases h : p ∈ (𝒜.chart a).source
  · rw [indicator_of_mem h]; exact ⟨h0 _, h1 _⟩
  · rw [indicator_of_notMem h]; simp

theorem setIntegral_sq_cutoff_mul_le_integral [Fact IntegralPropertiesHold] (h𝒜 : 𝒜.IsAdmissible) (G : OrthonormalFrameMetric 𝒜) (a : Fin 𝒜.numCharts) {rt : RealFourSpace → ℝ}
    (hc : Continuous rt) (hcs : HasCompactSupport rt) (hs : tsupport rt ⊆ 𝒜.chartTarget a)
    (h0 : ∀ x, 0 ≤ rt x) (h1 : ∀ x, rt x ≤ 1) {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f)
    (hf0 : ∀ b, ∀ x ∈ 𝒜.chartTarget b, 0 ≤ f b x) :
    ∫ x in 𝒜.chartTarget a, rt x ^ 2 * f a x * (G.frame a).volumeDensity x ≤ G.integral f := by
  have hM : G.IntegralProperties := (Fact.out (p := IntegralPropertiesHold)) G
  set F : X → ℝ := fun p => chartIndicator 𝒜 a rt p ^ 2 * 𝒜.globalize f p with hF
  have hFc : Continuous F := ((continuous_chartIndicator 𝒜 a hc hcs hs).pow 2).mul (h𝒜.continuous_globalize hf)
  have hh : 𝒜.IsContinuous (𝒜.localize F) := h𝒜.continuous_localize hFc
  have e1 : G.integral (𝒜.localize F) = ∫ x in 𝒜.chartTarget a, 𝒜.localize F a x * (G.frame a).volumeDensity x := by
    refine hM.int_eq_setIntegral_chart_of_isCompact a hh hcs.isCompact hs (fun p hp => ?_)
    rw [h𝒜.globalize_localize]
    simp [hF, chartIndicator_eq_zero_of_not_mem 𝒜 a hp]
  have e2 : ∫ x in 𝒜.chartTarget a, 𝒜.localize F a x * (G.frame a).volumeDensity x =
      ∫ x in 𝒜.chartTarget a, rt x ^ 2 * f a x * (G.frame a).volumeDensity x := by
    refine setIntegral_congr_fun ((h𝒜.isOpen_chartTarget a).measurableSet) (fun x hx => ?_)
    have hsx : (𝒜.chart a).symm x ∈ (𝒜.chart a).source := (𝒜.chart a).map_target hx
    simp only [FiniteAtlas.localize, Function.comp, hF, chartIndicator, indicator_of_mem hsx, (𝒜.chart a).right_inv hx,
      h𝒜.globalize_chart_symm hf.1 a x hx]
  have e3 : G.integral (𝒜.localize F) ≤ G.integral f := by
    refine hM.integral_mono hh hf (fun b x hx => ?_)
    simp only [FiniteAtlas.localize, Function.comp, hF, h𝒜.globalize_chart_symm hf.1 b x hx]
    have := chartIndicator_nonneg_and_le_one 𝒜 a h0 h1 ((𝒜.chart b).symm x)
    have := hf0 b x hx
    have : chartIndicator 𝒜 a rt ((𝒜.chart b).symm x) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  rw [← e2, ← e1]; exact e3

end SampleFunctionalBounds
end MonopoleEquations
