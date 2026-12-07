import MonopoleEquations.APrioriEstimates.APrioriHypotheses
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace SmoothWindowCutoffs

lemma continuous_smoothStepUp (a : ℝ) : Continuous (smoothStepUp a) := by
  unfold smoothStepUp
  exact Real.smoothTransition.continuous.comp (by fun_prop)

lemma continuous_smoothWindow (a b : ℝ) : Continuous (smoothWindow a b) := by
  unfold smoothWindow
  exact (continuous_smoothStepUp a).mul ((continuous_smoothStepUp (-b)).comp continuous_neg)

lemma smoothStepUp_nonneg (a t : ℝ) : 0 ≤ smoothStepUp a t := Real.smoothTransition.nonneg _
lemma smoothStepUp_le_one (a t : ℝ) : smoothStepUp a t ≤ 1 := Real.smoothTransition.le_one _

lemma smoothWindow_sq_le_one (a b t : ℝ) : smoothWindow a b t ^ 2 ≤ 1 := by
  unfold smoothWindow
  have h1 := smoothStepUp_nonneg a t
  have h2 := smoothStepUp_le_one a t
  have h3 := smoothStepUp_nonneg (-b) (-t)
  have h4 := smoothStepUp_le_one (-b) (-t)
  have h5 : smoothStepUp a t * smoothStepUp (-b) (-t) ≤ 1 := mul_le_one₀ h2 h3 h4
  have h6 : 0 ≤ smoothStepUp a t * smoothStepUp (-b) (-t) := mul_nonneg h1 h3
  nlinarith

lemma mem_Icc_of_smoothWindow_ne_zero {t : ℝ} (h : smoothWindow (1 / 2) 1 t ≠ 0) : 1 / 4 ≤ t ∧ t ≤ 5 / 4 := by
  unfold smoothWindow smoothStepUp at h
  constructor
  · by_contra hc
    exact h (by rw [Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 hc]), zero_mul])
  · by_contra hc
    exact h (by rw [Real.smoothTransition.zero_of_nonpos (x := 4 * (-t - -1) + 1)
      (by linarith [not_le.1 hc]), mul_zero])

lemma stepCutoff_nonneg (a t : ℝ) : 0 ≤ stepCutoff a t := Real.smoothTransition.nonneg _
lemma stepCutoff_eq_one_of_le {a t : ℝ} (h : t ≤ a) : stepCutoff a t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
lemma continuous_stepCutoff (a : ℝ) : Continuous (stepCutoff a) := by
  unfold stepCutoff
  exact Real.smoothTransition.continuous.comp (by fun_prop)

lemma tsupport_smoothWindow_sq_subset {X : Type} [TopologicalSpace X] {τ : X → ℝ} (hτ : Continuous τ) :
    tsupport (fun p => smoothWindow (1 / 2) 1 (τ p) ^ 2) ⊆ {p | 0 < τ p} := by
  have hc : IsClosed {p | 1 / 4 ≤ τ p} := isClosed_le continuous_const hτ
  have hs : Function.support (fun p => smoothWindow (1 / 2) 1 (τ p) ^ 2) ⊆ {p | 1 / 4 ≤ τ p} := by
    intro p hp
    have : smoothWindow (1 / 2) 1 (τ p) ≠ 0 := fun h0 => hp (by show smoothWindow (1 / 2) 1 (τ p) ^ 2 = 0; rw [h0]; norm_num)
    exact (mem_Icc_of_smoothWindow_ne_zero this).1
  intro p hp
  have : (1 / 4 : ℝ) ≤ τ p := closure_minimal hs hc hp
  show 0 < τ p
  linarith

lemma mem_of_tsupport_subset_of_eq_one {X : Type} [TopologicalSpace X] {ρ : X → ℝ} {Ω : Set X}
    (h : tsupport ρ ⊆ Ω) {p : X} (hp : ρ p = 1) : p ∈ Ω :=
  h (subset_tsupport _ (by simp [Function.mem_support, hp]))

end SmoothWindowCutoffs

open SmoothWindowCutoffs in
theorem pinnedEnergyLeDensityIntegral_holds [Fact SeedOrbitPolynomialBound] [Fact ScalarsCurrentsChartIndependent] [Fact IntegralPropertiesHold] : PinnedEnergyLeDensityIntegral := by
  intro δ₀ n hT C
  obtain ⟨⟨K, hK, hdK⟩, -, hpol, -⟩ := (Fact.out : SeedOrbitPolynomialBound)
  refine ⟨1, one_pos, K, hK, ?_⟩
  intro X _ _ _ _ _ _ _ 𝒜 B S Ω Y ζ R W ε v hA hε lam c α φ hR hε1 hZ
  have hMA := @Fact.out IntegralPropertiesHold _
  have hm : S.metric.frameGeometry.IntegralProperties := hMA S.metric.frameGeometry
  have hok := hA.qualitative
  have hτ : Continuous S.depth := hok.contMDiff_depth.continuous
  have hζ : Continuous ζ := hA.contMDiff_cutoff.continuous
  obtain ⟨h1, h2⟩ := (Fact.out : ScalarsCurrentsChartIndependent) δ₀ n hT X 𝒜 B S Ω hok
  have hOo : IsOpen {p | 0 < S.depth p} := isOpen_lt continuous_const hτ
  have hOΩ : {p | 0 < S.depth p} ⊆ Ω := fun p hp =>
    mem_of_tsupport_subset_of_eq_one hok.tsupport_cutoff_subset (hok.cutoff_eq_one_of_neg_one_le_depth p (by have : 0 < S.depth p := hp; linarith))
  have hu1c : Continuous fun p => smoothWindow (1 / 2) 1 (S.depth p) ^ 2 := ((continuous_smoothWindow _ _).comp hτ).pow 2
  have hu2c : Continuous fun p => stepCutoff 2 (S.depth p) * ζ p ^ 2 :=
    ((continuous_stepCutoff _).comp hτ).mul (hζ.pow 2)
  have hu2s : tsupport (fun p => stepCutoff 2 (S.depth p) * ζ p ^ 2) ⊆ Ω := by
    have hs : tsupport (fun p => stepCutoff 2 (S.depth p) * ζ p ^ 2) ⊆ tsupport ζ := by
      refine closure_mono fun p hp => ?_
      intro h0
      exact hp (by simp [h0])
    intro p hp
    exact mem_of_tsupport_subset_of_eq_one hok.tsupport_cutoff_subset (hA.seedCutoff_eventuallyEq_one p (hs hp)).self_of_nhds
  have cf : 𝒜.IsContinuous fun a x => 𝒜.localize (fun p => smoothWindow (1 / 2) 1 (S.depth p) ^ 2) a x * ‖φ a x‖ ^ 2 := by
    have := h2 c {p | 0 < S.depth p} α φ hZ.isSmoothConfiguration hOo hOΩ hZ.isUnitaryGauge
    dsimp only at this
    exact (this.1 _ hu1c (tsupport_smoothWindow_sq_subset hτ)).2.1
  have cg0 : 𝒜.IsContinuous fun a x => 𝒜.localize (fun p => stepCutoff 2 (S.depth p) * ζ p ^ 2) a x * S.localDefectDensity c a x :=
    ((h1 c hZ.isSmoothConfiguration).2.2 _ hu2c hu2s).1
  have cg : 𝒜.IsContinuous fun a x =>
      K * (𝒜.localize (fun p => stepCutoff 2 (S.depth p) * ζ p ^ 2) a x * S.localDefectDensity c a x) :=
    ⟨fun a b x hx => congrArg (K * ·) (cg0.1 a b x hx), fun a => continuousOn_const.mul (cg0.2 a)⟩
  have key := hm.integral_mono cf cg fun a x hx => by
    set p := (𝒜.chart a).symm x with hp
    have e1 : 𝒜.localize (fun p => smoothWindow (1 / 2) 1 (S.depth p) ^ 2) a x = smoothWindow (1 / 2) 1 (S.depth p) ^ 2 := rfl
    have e2 : 𝒜.localize (fun p => stepCutoff 2 (S.depth p) * ζ p ^ 2) a x = stepCutoff 2 (S.depth p) * ζ p ^ 2 := rfl
    have hd : seedOrbitPolynomial (c.matterField a x) ≤ S.localDefectDensity c a x := by
      show seedOrbitPolynomial (c.matterField a x) ≤ defectDensity (S.metric.frame a) (𝒜.localize S.conformalFactor a) (c.potential a) (c.matterField a) x
      unfold defectDensity
      have := sq_nonneg ‖twistedCovariantDeriv (S.metric.frame a) (𝒜.localize S.conformalFactor a) (c.potential a) (c.matterField a) x‖
      have := sq_nonneg ‖antiSelfDualFieldStrength (S.metric.frame a) (c.potential a) x‖
      linarith
    by_cases h0 : smoothWindow (1 / 2) 1 (S.depth p) = 0
    · have hd0 : 0 ≤ S.localDefectDensity c a x := (hpol _).trans hd
      have hc0 := stepCutoff_nonneg 2 (S.depth p)
      rw [e1, e2, h0]
      have : 0 ≤ K * (stepCutoff 2 (S.depth p) * ζ p ^ 2 * S.localDefectDensity c a x) := by positivity
      simpa using this
    · obtain ⟨l1, l2⟩ := mem_Icc_of_smoothWindow_ne_zero h0
      have hxO : x ∈ 𝒜.chartTargetOver {p | 0 < S.depth p} a := ⟨hx, by
        show 0 < S.depth p
        linarith⟩
      have hφ := (hZ.isUnitaryGauge.norm_lt_and_norm_eq_distSeedOrbit a x hxO).2
      have hζ1 : ζ p = 1 := hA.cutoff_eq_one_of_depth_ge p (by linarith)
      have hc1 : stepCutoff 2 (S.depth p) = 1 := stepCutoff_eq_one_of_le (by linarith)
      rw [e1, e2, hc1, hζ1, hφ]
      calc smoothWindow (1 / 2) 1 (S.depth p) ^ 2 * distSeedOrbit (c.matterField a x) ^ 2 ≤ 1 * distSeedOrbit (c.matterField a x) ^ 2 :=
            mul_le_mul_of_nonneg_right (smoothWindow_sq_le_one _ _ _) (sq_nonneg _)
        _ ≤ K * seedOrbitPolynomial (c.matterField a x) := by simpa using hdK (c.matterField a x)
        _ ≤ K * (1 * 1 ^ 2 * S.localDefectDensity c a x) := by
            simpa using mul_le_mul_of_nonneg_left hd hK.le
  calc S.windowedMatterNormSq φ ≤ _ := key
    _ = K * S.weightedIntegral (fun p => stepCutoff 2 (S.depth p) * ζ p ^ 2) (S.localDefectDensity c) := hm.integral_const_mul K _

instance instFactLowEnergyGap [Fact SeedOrbitPolynomialBound] [Fact ScalarsCurrentsChartIndependent] [Fact IntegralPropertiesHold] :
    Fact PinnedEnergyLeDensityIntegral := ⟨pinnedEnergyLeDensityIntegral_holds⟩

end MonopoleEquations
