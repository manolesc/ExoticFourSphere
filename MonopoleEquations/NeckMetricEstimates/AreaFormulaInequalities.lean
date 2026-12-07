import MonopoleEquations.NeckMetricEstimates.ChartImageVolumeBound
open scoped ContDiff Manifold Topology ENNReal NNReal
open MeasureTheory Set
noncomputable section
namespace MonopoleEquations

theorem areaFormulaInequalities : AreaFormulaInequalities := by
  intro X _ _ _ _ _ _ _ 𝒜 G Ω W ψ e O hL D hD hDW
  obtain ⟨P, hdisj, hPm, hDP, hPs, hinj⟩ := ChartVolumeDecomposition.exists_injOn_measurable_partition hL hD hDW
  have key := fun (i : Fin 𝒜.numCharts × ℕ) (u : X → ℝ≥0∞) (hu : Measurable u) =>
    ChartVolumeDecomposition.lintegral_image_eq_lintegral_volumeDensity G hL i.1 (hPm i) (hPs i) (hinj i) hu
  have hPD : ∀ i, P i ⊆ D := fun i => hDP ▸ subset_iUnion P i
  constructor
  · calc G.frameVolumeMeasure (ψ '' D) = G.frameVolumeMeasure (⋃ i, ψ '' P i) := by rw [hDP, image_iUnion]
      _ ≤ ∑' i, G.frameVolumeMeasure (ψ '' P i) := measure_iUnion_le _
      _ = ∑' i, ∫⁻ x in P i, ENNReal.ofReal (e.volumeDensity x) := by
          congr 1; funext i
          have := (key i 1 measurable_const).2
          simpa using this
      _ = ∫⁻ x in D, ENNReal.ofReal (e.volumeDensity x) := by rw [hDP, lintegral_iUnion hPm hdisj]
  · intro m u hu hm
    calc ∫⁻ x in D, u (ψ x) * ENNReal.ofReal (e.volumeDensity x)
          = ∑' i, ∫⁻ x in P i, u (ψ x) * ENNReal.ofReal (e.volumeDensity x) := by
            rw [hDP, lintegral_iUnion hPm hdisj]
      _ = ∑' i, ∫⁻ p in ψ '' P i, u p ∂G.frameVolumeMeasure := by
            congr 1; funext i; exact ((key i u hu).2).symm
      _ = ∑' i, ∫⁻ p, (ψ '' P i).indicator u p ∂G.frameVolumeMeasure := by
            congr 1; funext i; rw [lintegral_indicator (key i u hu).1]
      _ = ∫⁻ p, ∑' i, (ψ '' P i).indicator u p ∂G.frameVolumeMeasure :=
            (lintegral_tsum fun i => (hu.indicator (key i u hu).1).aemeasurable).symm
      _ ≤ ∫⁻ p, (m : ℝ≥0∞) * u p ∂G.frameVolumeMeasure :=
            lintegral_mono fun p => ChartVolumeDecomposition.tsum_indicator_image_le_mul hdisj hPD hm u p
      _ = m * ∫⁻ p, u p ∂G.frameVolumeMeasure := lintegral_const_mul _ hu

instance instFactAreaFormulaInequalities : Fact AreaFormulaInequalities := ⟨areaFormulaInequalities⟩

end MonopoleEquations
