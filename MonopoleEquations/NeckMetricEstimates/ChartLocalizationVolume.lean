import MonopoleEquations.NeckMetricEstimates.ChartLocalization
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology ENNReal
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace ChartLocalizationBounds

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]

theorem toReal_volume_le_of_volumeLe [Fact AdaptedIsLocalIsometry] [Fact AreaFormulaInequalities] {ι : Type} (F : LocalFrameSystem X ι) (Ω : Set X) {𝒜 : FiniteAtlas X}
    (G : OrthonormalFrameMetric 𝒜) (s : ℝ) (hG : ∀ i, ∃ O, G.IsLocalIsometry Ω (F.domain i) (F.parametrization i) (F.frame i s) O) {T : Set X} {c : ℝ}
    (h : F.VolumeLe Ω s T c) : (G.frameVolumeMeasure T).toReal ≤ c := by
  obtain ⟨hc, n, W, D, ψ, e, hj, hT, hsum⟩ := h
  have hloc := (@Fact.out AdaptedIsLocalIsometry _) F Ω G s hG
  have h1 : G.frameVolumeMeasure T ≤ ENNReal.ofReal c := by
    calc G.frameVolumeMeasure T ≤ G.frameVolumeMeasure (⋃ j, ψ j '' D j) := measure_mono hT
      _ ≤ ∑ j, G.frameVolumeMeasure (ψ j '' D j) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ j, ∫⁻ x in D j, ENNReal.ofReal ((e j).volumeDensity x) := Finset.sum_le_sum fun j _ => by
          obtain ⟨O, hO⟩ := hloc (W j) (ψ j) (e j) (hj j).1
          exact ((@Fact.out AreaFormulaInequalities _) G Ω (W j) (ψ j) (e j) O hO (D j) (hj j).2.1 (hj j).2.2).1
      _ ≤ _ := hsum
  calc (G.frameVolumeMeasure T).toReal ≤ (ENNReal.ofReal c).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    _ = c := ENNReal.toReal_ofReal hc

theorem le_toReal_volume_univ_of_totalVolumeGe [Fact AdaptedIsLocalIsometry] [Fact AreaFormulaInequalities] [Fact IntegralPropertiesHold] {ι : Type} (F : LocalFrameSystem X ι) (Ω : Set X)
    {𝒜 : FiniteAtlas X} (G : OrthonormalFrameMetric 𝒜) (s : ℝ) (hG : ∀ i, ∃ O, G.IsLocalIsometry Ω (F.domain i) (F.parametrization i) (F.frame i s) O) {c : ℝ}
    (h : F.TotalVolumeGe Ω s c) : c ≤ (G.frameVolumeMeasure univ).toReal := by
  obtain ⟨W, D, ψ, e, hAd, hD, hDW, hinj, hle⟩ := h
  obtain ⟨O, hO⟩ := (@Fact.out AdaptedIsLocalIsometry _) F Ω G s hG W ψ e hAd
  have hm : MultiplicityLe ψ D 1 := fun y => by
    rw [Nat.cast_one, Set.encard_le_one_iff]
    intro a b ha hb
    exact hinj ha.1 hb.1 ((Set.mem_singleton_iff.mp ha.2).trans (Set.mem_singleton_iff.mp hb.2).symm)
  have h2 := ((@Fact.out AreaFormulaInequalities _) G Ω W ψ e O hO D hD hDW).2 1 (fun _ => 1) measurable_const hm
  have h3 : ENNReal.ofReal c ≤ G.frameVolumeMeasure univ := by
    calc ENNReal.ofReal c ≤ ∫⁻ x in D, ENNReal.ofReal (e.volumeDensity x) := hle
      _ = ∫⁻ x in D, (fun _ : X => (1 : ℝ≥0∞)) (ψ x) * ENNReal.ofReal (e.volumeDensity x) := by simp
      _ ≤ ((1 : ℕ) : ℝ≥0∞) * ∫⁻ p, (fun _ : X => (1 : ℝ≥0∞)) p ∂G.frameVolumeMeasure := h2
      _ = G.frameVolumeMeasure univ := by simp
  have hfin := ((@Fact.out IntegralPropertiesHold _) G).isFiniteMeasure_volume
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp h3

theorem mul_setIntegral_ball_le_integral_volume [Fact AreaFormulaInequalities] [Fact IntegralPropertiesHold] {𝒜 : FiniteAtlas X} {G : OrthonormalFrameMetric 𝒜} {Ω : Set X} {ψ : RealFourSpace → X}
    {e : Frame} {O : Fin 𝒜.numCharts → RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} (hL : G.IsLocalIsometry Ω (ball 0 1) ψ e O) {m : ℕ}
    (hm : MultiplicityLe ψ (ball 0 1) m) {W : ℝ} (hW : 0 ≤ W) (hWle : W * m ≤ 1) (u : X → ℝ)
    (hu : Continuous u) (hu0 : ∀ y, 0 ≤ u y) :
    W * ∫ x in ball (0 : RealFourSpace) 1, u (ψ x) * e.volumeDensity x ≤ ∫ y, u y ∂G.frameVolumeMeasure := by
  have hfin := ((@Fact.out IntegralPropertiesHold _) G).isFiniteMeasure_volume
  have hi : Integrable u G.frameVolumeMeasure :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace u)
  have hB : ∫ y, u y ∂G.frameVolumeMeasure = (∫⁻ y, ENNReal.ofReal (u y) ∂G.frameVolumeMeasure).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hu0) hi.aestronglyMeasurable
  have hBt : ∫⁻ y, ENNReal.ofReal (u y) ∂G.frameVolumeMeasure ≠ ⊤ := hi.lintegral_lt_top.ne
  have hA := ((@Fact.out AreaFormulaInequalities _) G Ω (ball 0 1) ψ e O hL (ball 0 1) measurableSet_ball
    subset_rfl).2 m (fun y => ENNReal.ofReal (u y)) (ENNReal.measurable_ofReal.comp hu.measurable) hm
  have hvol : ∀ x, 0 ≤ e.volumeDensity x := fun x => inv_nonneg.mpr (abs_nonneg _)
  by_cases hI : Integrable (fun x => u (ψ x) * e.volumeDensity x) (volume.restrict (ball (0 : RealFourSpace) 1))
  · rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x => mul_nonneg (hu0 _) (hvol x)) hI.aestronglyMeasurable, hB]
    have h1 : ∫⁻ x in ball (0 : RealFourSpace) 1, ENNReal.ofReal (u (ψ x) * e.volumeDensity x) ≤
        m * ∫⁻ y, ENNReal.ofReal (u y) ∂G.frameVolumeMeasure := by
      simp_rw [ENNReal.ofReal_mul (hu0 _)]; exact hA
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) hBt) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h2
    have h3 : 0 ≤ (∫⁻ y, ENNReal.ofReal (u y) ∂G.frameVolumeMeasure).toReal := ENNReal.toReal_nonneg
    calc W * _ ≤ W * (m * (∫⁻ y, ENNReal.ofReal (u y) ∂G.frameVolumeMeasure).toReal) :=
          mul_le_mul_of_nonneg_left h2 hW
      _ = (W * m) * (∫⁻ y, ENNReal.ofReal (u y) ∂G.frameVolumeMeasure).toReal := by ring
      _ ≤ 1 * (∫⁻ y, ENNReal.ofReal (u y) ∂G.frameVolumeMeasure).toReal := mul_le_mul_of_nonneg_right hWle h3
      _ = _ := one_mul _
  · rw [integral_undef hI, mul_zero]; exact integral_nonneg hu0

end ChartLocalizationBounds
end MonopoleEquations
