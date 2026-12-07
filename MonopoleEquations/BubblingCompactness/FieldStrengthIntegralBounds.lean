import MonopoleEquations.BubblingCompactness.FieldStrengthNormDecomposition
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace FieldStrengthEnergyBounds

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}
theorem isContinuous_const (c : ℝ) : 𝒜.IsContinuous (fun _ _ => c) :=
  ⟨fun _ _ _ _ => rfl, fun _ => continuousOn_const⟩
theorem isContinuous_add {f g : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) (hg : 𝒜.IsContinuous g) :
    𝒜.IsContinuous (fun a x => f a x + g a x) :=
  ⟨fun a b x hx => by dsimp only; rw [hf.1 a b x hx, hg.1 a b x hx], fun a => (hf.2 a).add (hg.2 a)⟩
theorem isContinuous_const_mul (c : ℝ) {f : 𝒜.LocalFamily ℝ} (hf : 𝒜.IsContinuous f) : 𝒜.IsContinuous (fun a x => c * f a x) :=
  ⟨fun a b x hx => by dsimp only; rw [hf.1 a b x hx], fun a => continuousOn_const.mul (hf.2 a)⟩
theorem isContinuous_sum {κ : Type} (S : Finset κ) {f : κ → 𝒜.LocalFamily ℝ} (h : ∀ i ∈ S, 𝒜.IsContinuous (f i)) :
    𝒜.IsContinuous (fun a x => ∑ i ∈ S, f i a x) :=
  ⟨fun a b x hx => Finset.sum_congr rfl fun i hi => (h i hi).1 a b x hx,
    fun a => continuousOn_finsetSum S fun i hi => (h i hi).2 a⟩
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X}

theorem setIntegral_ball_le_integral_div [Fact AtlasPropertiesHold] [Fact IntegralPropertiesHold] [MeasurableSpace X] [BorelSpace X] (G : OrthonormalFrameMetric 𝒜)
    {g : 𝒜.LocalFamily ℝ} (hg : 𝒜.IsContinuous g) (hg0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, 0 ≤ g a x) (a : Fin 𝒜.numCharts) {x : RealFourSpace}
    {ρ c : ℝ} (hball : ball x ρ ⊆ 𝒜.chartTarget a) (hc : 0 < c) (hvol : ∀ y ∈ ball x ρ, c ≤ (G.frame a).volumeDensity y)
    (hint : IntegrableOn (g a) (ball x ρ)) :
    ∫ y in ball x ρ, g a y ≤ G.integral g / c := by
  have hA : 𝒜.IsAdmissible := (@Fact.out AtlasPropertiesHold _ : AtlasPropertiesHold) 𝒜
  have hM : G.IntegralProperties := (@Fact.out IntegralPropertiesHold _ : IntegralPropertiesHold) G
  have hglue0 : ∀ p, 0 ≤ 𝒜.globalize g p := fun p =>
    hg0 _ _ ((𝒜.chart (𝒜.chartIndex p)).map_source (hA.mem_chart_chartIndex_source p))
  have hgc : Continuous (𝒜.globalize g) := hA.continuous_globalize hg
  have hgi : Integrable (𝒜.globalize g) G.frameVolumeMeasure := hM.integrable_globalize hg
  have hS : (𝒜.chart a).symm '' ball x ρ = (𝒜.chart a).source ∩ 𝒜.chart a ⁻¹' ball x ρ :=
    (𝒜.chart a).symm_image_eq_source_inter_preimage hball
  have hSo : IsOpen ((𝒜.chart a).symm '' ball x ρ) := hS ▸ (𝒜.chart a).isOpen_inter_preimage isOpen_ball
  have hSsub : (𝒜.chart a).symm '' ball x ρ ⊆ (𝒜.chart a).source := hS ▸ inter_subset_left
  have himg : 𝒜.chart a '' ((𝒜.chart a).symm '' ball x ρ) = ball x ρ :=
    (𝒜.chart a).toPartialEquiv.image_symm_image_of_subset_target hball
  have hlin := hM.lintegral_eq_lintegral_chart a (f := fun p => ENNReal.ofReal (𝒜.globalize g p))
    (ENNReal.measurable_ofReal.comp hgc.measurable) hSo.measurableSet hSsub
  rw [himg] at hlin
  have hI0 : 0 ≤ ∫ y in ball x ρ, g a y :=
    setIntegral_nonneg measurableSet_ball fun y hy => hg0 a y (hball hy)
  have key : ENNReal.ofReal ((∫ y in ball x ρ, g a y) * c) ≤ ENNReal.ofReal (G.integral g) := by
    have h1 : ENNReal.ofReal (∫ y in ball x ρ, g a y) = ∫⁻ y in ball x ρ, ENNReal.ofReal (g a y) :=
      ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_ball).2
        (Eventually.of_forall fun y hy => hg0 a y (hball hy)))
    rw [ENNReal.ofReal_mul hI0, h1, ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    calc ∫⁻ y in ball x ρ, ENNReal.ofReal (g a y) * ENNReal.ofReal c
        ≤ ∫⁻ y in ball x ρ, ENNReal.ofReal (𝒜.globalize g ((𝒜.chart a).symm y)) *
            ENNReal.ofReal ((G.frame a).volumeDensity y) := by
          refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
          rw [hA.globalize_chart_symm hg.1 a y (hball hy)]
          exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hvol y hy))
      _ = ∫⁻ p in (𝒜.chart a).symm '' ball x ρ, ENNReal.ofReal (𝒜.globalize g p) ∂G.frameVolumeMeasure := hlin.symm
      _ ≤ ∫⁻ p, ENNReal.ofReal (𝒜.globalize g p) ∂G.frameVolumeMeasure := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (G.integral g) :=
          (ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hglue0)).symm
  have hJ : 0 ≤ G.integral g := hM.integral_nonneg hg0
  rw [le_div_iff₀ hc]
  exact (ENNReal.ofReal_le_ofReal_iff hJ).1 key

end

end FieldStrengthEnergyBounds
end MonopoleEquations
