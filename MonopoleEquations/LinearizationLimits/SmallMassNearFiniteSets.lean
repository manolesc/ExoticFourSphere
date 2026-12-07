import MonopoleEquations.LinearizationLimits.UniformIntegralPowFourBound
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace UniformIntegralPowFourBound

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]

theorem volume_singleton [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) (p : X) : G.frameVolumeMeasure {p} = 0 := by
  have hA := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hM := (@Fact.out IntegralPropertiesHold _) G
  have := hM.lintegral_eq_lintegral_chart (𝒜.chartIndex p) (f := fun _ => (1 : ENNReal)) measurable_const
    (measurableSet_singleton p) (singleton_subset_iff.2 (hA.mem_chart_chartIndex_source p))
  rw [setLIntegral_one, image_singleton] at this
  rw [this, Measure.restrict_eq_zero.2 (measure_singleton _), lintegral_zero_measure]

theorem exists_isOpen_superset_volume_lt [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) (S : Finset X) {η : ℝ}
    (hη : 0 < η) : ∃ V : Set X, IsOpen V ∧ ↑S ⊆ V ∧ G.frameVolumeMeasure V < ENNReal.ofReal η := by
  have hA := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hM := (@Fact.out IntegralPropertiesHold _) G
  have := hM.isFiniteMeasure_volume
  have hpt : ∀ p : X, ∃ W : ℕ → Set X, (∀ n, IsOpen (W n)) ∧ (∀ n, p ∈ W n) ∧
      Tendsto (fun n => G.frameVolumeMeasure (W n)) atTop (𝓝 0) := by
    intro p
    have hp : p ∈ (𝒜.chart (𝒜.chartIndex p)).source := hA.mem_chart_chartIndex_source p
    let W : ℕ → Set X := fun n => (𝒜.chart (𝒜.chartIndex p)).source ∩
      𝒜.chart (𝒜.chartIndex p) ⁻¹' ball (𝒜.chart (𝒜.chartIndex p) p) (1 / ((n : ℝ) + 1))
    have hWo : ∀ n, IsOpen (W n) := fun n =>
      (𝒜.chart (𝒜.chartIndex p)).continuousOn.isOpen_inter_preimage (𝒜.chart (𝒜.chartIndex p)).open_source isOpen_ball
    refine ⟨W, hWo, fun n => ⟨hp, mem_ball_self (by positivity)⟩, ?_⟩
    have hanti : Antitone W := fun m n hmn x hx =>
      ⟨hx.1, ball_subset_ball (Nat.one_div_le_one_div hmn) hx.2⟩
    have hlim := tendsto_measure_iInter_atTop (fun n => (hWo n).measurableSet.nullMeasurableSet)
      hanti ⟨0, measure_ne_top G.frameVolumeMeasure _⟩
    have hsub : (⋂ n, W n) ⊆ {p} := by
      intro x hx
      simp only [mem_iInter] at hx
      have hxs := (hx 0).1
      have hd : dist (𝒜.chart (𝒜.chartIndex p) x) (𝒜.chart (𝒜.chartIndex p) p) = 0 := by
        refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_) dist_nonneg
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
        have := (hx n).2
        simp only [mem_preimage, mem_ball] at this
        linarith
      exact (𝒜.chart (𝒜.chartIndex p)).injOn hxs hp (dist_eq_zero.1 hd)
    rw [measure_mono_null hsub (volume_singleton G p)] at hlim
    exact hlim
  choose W hWo hWp hWtend using hpt
  have hs : Tendsto (fun n => ∑ p ∈ S, G.frameVolumeMeasure (W p n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum S fun p _ => hWtend p
  have ht : Tendsto (fun n => G.frameVolumeMeasure (⋃ p ∈ S, W p n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => zero_le)
      (fun n => measure_biUnion_finset_le S _)
  obtain ⟨n, hn⟩ := ((tendsto_order.1 ht).2 _ (ENNReal.ofReal_pos.2 hη)).exists
  exact ⟨⋃ p ∈ S, W p n, isOpen_biUnion fun p _ => hWo p n, fun p hp => mem_biUnion hp (hWp p n), hn⟩

theorem exists_continuous_eq_one_nhdsSet_eq_zero_compl (S : Finset X) {V : Set X} (hV : IsOpen V) (hSV : ↑S ⊆ V) :
    ∃ φ : X → ℝ, Continuous φ ∧ (∀ q, 0 ≤ φ q ∧ φ q ≤ 1) ∧ (∀ᶠ q in 𝓝ˢ (↑S : Set X), φ q = 1) ∧
      ∀ q, q ∉ V → φ q = 0 := by
  obtain ⟨U, hUo, hSU, hUV⟩ := normal_exists_closure_subset S.finite_toSet.isClosed hV hSV
  obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl
    isClosed_closure (Disjoint.mono_right hUV disjoint_compl_left)
  refine ⟨f, f.continuous, fun q => ⟨(hf q).1, (hf q).2⟩, ?_, fun q hq => by simpa using hf0 hq⟩
  exact Filter.mem_of_superset (hUo.mem_nhdsSet.2 hSU) fun q hq => by
    simpa using hf1 (subset_closure hq)

theorem integral_sq_le_of_volume_lt [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold] {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) {φ : X → ℝ}
    (hφ : Continuous φ) (hφ1 : ∀ q, 0 ≤ φ q ∧ φ q ≤ 1) {V : Set X} (hV : IsOpen V)
    (hφV : ∀ q, q ∉ V → φ q = 0) {η : ℝ} (hη : 0 ≤ η) (hμ : G.frameVolumeMeasure V < ENNReal.ofReal η) :
    G.integral (𝒜.localize fun q => φ q ^ 2) ≤ η := by
  have hA := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hM := (@Fact.out IntegralPropertiesHold _) G
  have := hM.isFiniteMeasure_volume
  have hint : Integrable (fun q => φ q ^ 2) G.frameVolumeMeasure := by
    have := hM.integrable_globalize (hA.continuous_localize (hφ.pow 2)); rwa [hA.globalize_localize] at this
  unfold OrthonormalFrameMetric.integral
  rw [hA.globalize_localize]
  calc ∫ q, φ q ^ 2 ∂G.frameVolumeMeasure ≤ ∫ q, V.indicator (fun _ => (1 : ℝ)) q ∂G.frameVolumeMeasure :=
        integral_mono hint ((integrable_const (1 : ℝ)).indicator hV.measurableSet) fun q => by
          by_cases hq : q ∈ V
          · rw [indicator_of_mem hq]; nlinarith [hφ1 q]
          · rw [indicator_of_notMem hq, hφV q hq]; norm_num
    _ = G.frameVolumeMeasure.real V := by
        rw [integral_indicator hV.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ η := ENNReal.toReal_le_of_le_ofReal hη hμ.le

end UniformIntegralPowFourBound

theorem smallMassNearFiniteSets_of_covariantBallEstimate [Fact CovariantBallEstimate] [Fact CurvatureVolumeBounded] [Fact IntegralOfCompatibleFamily] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold]
    [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] : SmallMassNearFiniteSets := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B M hP hM S ε hε
  have hGB := @Fact.out CurvatureVolumeBounded _
  obtain ⟨Cg, hCg, hg⟩ := hGB r s V X P 𝒜 B M hP hM
  obtain ⟨Cs, hCs⟩ := uniformL4Bound r s V X P 𝒜 B M hP hM
  have hA := (@Fact.out AtlasPropertiesHold _) 𝒜
  have hMA := @Fact.out IntegralPropertiesHold _
  have hCA := @Fact.out HasSmoothSectionCalculus _
  have hC1 : 0 < |Cs| + 1 := by positivity
  set η := ε ^ 2 / (Cg * (|Cs| + 1)) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨Vs, hVo, hSV, hμ⟩ := UniformIntegralPowFourBound.exists_isOpen_superset_volume_lt (M 0).frameGeometry S hη
  obtain ⟨φ, hφc, hφ1, hφS, hφV⟩ := UniformIntegralPowFourBound.exists_continuous_eq_one_nhdsSet_eq_zero_compl S hVo hSV
  refine ⟨φ, hφc, hφ1, hφS, fun t ht W _ _ _ κ Γ hκ hΓ u hu => ?_⟩
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hm := hMA (M t).frameGeometry
  have hn := (hCA (M t).frameGeometry κ κ).isSmooth_norm_sq hκ hu
  have hfc : 𝒜.IsContinuous (𝒜.localize φ) := hA.continuous_localize hφc
  have hf2c : 𝒜.IsContinuous (𝒜.localize fun q => φ q ^ 2) := hA.continuous_localize (hφc.pow 2)
  have hI0 := UniformIntegralPowFourBound.integral_sq_le_of_volume_lt (M 0).frameGeometry hφc hφ1 hVo hφV hη.le hμ
  have hIt : (M t).frameGeometry.integral (𝒜.localize fun q => φ q ^ 2) ≤ Cg * η :=
    ((hg t ht).2.2.2 0 h0 _ hf2c fun a x _ => sq_nonneg _).trans
      (mul_le_mul_of_nonneg_left hI0 hCg.le)
  have hcs : (M t).frameGeometry.integral (fun a x => 𝒜.localize φ a x * ‖u a x‖ ^ 2) ^ 2 ≤
      (M t).frameGeometry.integral (𝒜.localize fun q => φ q ^ 2) *
        (M t).frameGeometry.integral (fun a x => (‖u a x‖ ^ 2) ^ 2) := hm.integral_mul_sq_le_mul_integral_sq hfc hn.2.1
  have hq : (M t).frameGeometry.integral (fun a x => (‖u a x‖ ^ 2) ^ 2) = (M t).integralNormPowFour u := by
    unfold CompatibleMetric.integralNormPowFour; congr 1; funext a x; ring
  have hsob := hCs t ht W κ Γ hκ hΓ u hu
  set N := (M t).l2NormSq u + (M t).l2NormSq fun a => covariantDeriv ((M t).frame a) (Γ a) (u a) with hNdef
  have hN : 0 ≤ N := add_nonneg (hm.integral_nonneg fun a x _ => by positivity)
    (hm.integral_nonneg fun a x _ => by positivity)
  have h4 : 0 ≤ (M t).integralNormPowFour u := hm.integral_nonneg fun a x _ => by positivity
  have key : (M t).frameGeometry.integral (fun a x => 𝒜.localize φ a x * ‖u a x‖ ^ 2) ^ 2 ≤ (ε * N) ^ 2 := by
    calc _ ≤ _ := hcs
      _ ≤ (Cg * η) * ((|Cs| + 1) * N ^ 2) := by
        rw [hq]
        refine mul_le_mul hIt ?_ h4 (by positivity)
        exact hsob.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self Cs]) (sq_nonneg _))
      _ = (ε * N) ^ 2 := by
        rw [hηdef]; field_simp
  exact (abs_le_of_sq_le_sq' key (mul_nonneg hε.le hN)).2

instance instFactSmallBallNormEstimate
    [Fact CovariantBallEstimate] [Fact CurvatureVolumeBounded] [Fact IntegralOfCompatibleFamily] [Fact IntegralPropertiesHold] [Fact AtlasPropertiesHold]
    [Fact HasSmoothSectionCalculus] [Fact HasMetricConnectionCalculus] : Fact SmallMassNearFiniteSets := ⟨smallMassNearFiniteSets_of_covariantBallEstimate⟩

end MonopoleEquations
