import MonopoleEquations.BubblingCompactness.EnergyIntegralDecomposition
import MonopoleEquations.BubblingCompactness.FactorNormSqIntegralLimit
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PointMassDecomposition

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] {𝒜 : FiniteAtlas X} {S : Finset X}
  {a : X → Fin 𝒜.numCharts} {r : X → ℝ} {β : X → X → ℝ}

theorem tendsto_integral_of_tendsto_pieces_of_tendsto_remainders (hadm : 𝒜.IsAdmissible) (hB : IsolatingBumpFamily 𝒜 S a r β) {φ : X → ℝ} (hφ : Continuous φ)
    {χ : Fin 𝒜.numCharts → X → ℝ} (hχ : 𝒜.IsPartitionOfUnity χ) {ι : Type} {l : Filter ι} {Gn : ι → OrthonormalFrameMetric 𝒜}
    {G' : OrthonormalFrameMetric 𝒜} (hGn : ∀ n, (Gn n).IntegralProperties) (hG' : G'.IntegralProperties) {wn : ι → 𝒜.LocalFamily ℝ}
    {w' : 𝒜.LocalFamily ℝ} (hwn : ∀ᶠ n in l, 𝒜.IsContinuous (wn n)) (hw' : 𝒜.IsContinuous w') (e' : Fin 𝒜.numCharts → Frame)
    (hGe : ∀ b, G'.frame b = e' b) (δ : X → ℝ)
    (hpiece : ∀ p ∈ S, Tendsto (fun n => ∫ x in Metric.ball (𝒜.chart (a p) p) (2 * r p),
        localizedPieceInChart 𝒜 a β φ p x * (wn n (a p) x * ((Gn n).frame (a p)).volumeDensity x)) l
      (𝓝 ((∫ x in Metric.ball (𝒜.chart (a p) p) (2 * r p),
        localizedPieceInChart 𝒜 a β φ p x * (w' (a p) x * (e' (a p)).volumeDensity x)) + δ p * φ p)))
    (hrest : ∀ b, Tendsto (fun n => ∫ x in 𝒜.chartTargetOver (↑S)ᶜ b,
        remainderPieceInChart 𝒜 S β χ φ b x * (wn n b x * ((Gn n).frame b).volumeDensity x)) l
      (𝓝 (∫ x in 𝒜.chartTargetOver (↑S)ᶜ b, remainderPieceInChart 𝒜 S β χ φ b x * (w' b x * (e' b).volumeDensity x)))) :
    Tendsto (fun n => (Gn n).integral (fun b x => 𝒜.localize φ b x * wn n b x)) l
      (𝓝 (G'.integral (fun b x => 𝒜.localize φ b x * w' b x) + ∑ p ∈ S, δ p * φ p)) := by
  have hd' := integral_eq_sum_localizedPiece_add_sum_remainder hadm hG' hB hφ hχ hw'
  simp only [hGe] at hd'
  rw [hd']
  have h := (tendsto_finsetSum S hpiece).add (tendsto_finsetSum Finset.univ fun b _ => hrest b)
  rw [Finset.sum_add_distrib] at h
  have hL : ((∑ p ∈ S, ∫ x in Metric.ball (𝒜.chart (a p) p) (2 * r p),
        localizedPieceInChart 𝒜 a β φ p x * (w' (a p) x * (e' (a p)).volumeDensity x)) + ∑ p ∈ S, δ p * φ p) +
      (∑ b, ∫ x in 𝒜.chartTargetOver (↑S)ᶜ b, remainderPieceInChart 𝒜 S β χ φ b x * (w' b x * (e' b).volumeDensity x)) =
      ((∑ p ∈ S, ∫ x in Metric.ball (𝒜.chart (a p) p) (2 * r p),
        localizedPieceInChart 𝒜 a β φ p x * (w' (a p) x * (e' (a p)).volumeDensity x)) +
      (∑ b, ∫ x in 𝒜.chartTargetOver (↑S)ᶜ b, remainderPieceInChart 𝒜 S β χ φ b x * (w' b x * (e' b).volumeDensity x))) +
        ∑ p ∈ S, δ p * φ p := by ring
  rw [hL] at h
  refine h.congr' ?_
  filter_upwards [hwn] with n hn
  exact (integral_eq_sum_localizedPiece_add_sum_remainder hadm (hGn n) hB hφ hχ hn).symm

end PointMassDecomposition
end MonopoleEquations
