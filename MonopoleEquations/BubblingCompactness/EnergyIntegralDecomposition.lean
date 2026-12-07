import MonopoleEquations.BubblingCompactness.LocalizedEnergyPieces
open scoped ContDiff Topology Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace PointMassDecomposition

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {S : Finset X}
  {a : X → Fin 𝒜.numCharts} {r : X → ℝ} {β : X → X → ℝ}

theorem isContinuous_localize_mul (hadm : 𝒜.IsAdmissible) {ψ : X → ℝ} (hψ : Continuous ψ) {w : 𝒜.LocalFamily ℝ} (hw : 𝒜.IsContinuous w) :
    𝒜.IsContinuous (fun b x => 𝒜.localize ψ b x * w b x) := by
  refine ⟨fun b c x hx => ?_, fun b => ((hadm.continuous_localize hψ).2 b).mul (hw.2 b)⟩
  simp only
  rw [hadm.isCompatible_localize ψ b c x hx, hw.1 b c x hx]

theorem isContinuous_sum {ι : Type} (s : Finset ι) {f : ι → 𝒜.LocalFamily ℝ} (hf : ∀ i ∈ s, 𝒜.IsContinuous (f i)) :
    𝒜.IsContinuous (fun b x => ∑ i ∈ s, f i b x) := by
  refine ⟨fun b c x hx => Finset.sum_congr rfl fun i hi => (hf i hi).1 b c x hx,
    fun b => continuousOn_finsetSum _ fun i hi => (hf i hi).2 b⟩

variable [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X]

theorem integral_localize_bump_mul_eq_integral_ball (hadm : 𝒜.IsAdmissible) {G : OrthonormalFrameMetric 𝒜} (hG : G.IntegralProperties) (hB : IsolatingBumpFamily 𝒜 S a r β) {φ : X → ℝ}
    (hφ : Continuous φ) {w : 𝒜.LocalFamily ℝ} (hw : 𝒜.IsContinuous w) {p : X} (hp : p ∈ S) :
    G.integral (fun b x => 𝒜.localize (fun y => β p y * φ y) b x * w b x) =
      ∫ x in Metric.ball (𝒜.chart (a p) p) (2 * r p),
        localizedPieceInChart 𝒜 a β φ p x * (w (a p) x * (G.frame (a p)).volumeDensity x) := by
  have hr := hB.radius_pos p hp
  have hcf : 𝒜.IsContinuous (fun b x => 𝒜.localize (fun y => β p y * φ y) b x * w b x) :=
    isContinuous_localize_mul hadm (ψ := fun y => β p y * φ y) ((hB.continuous p hp).mul hφ) hw
  rw [hG.int_eq_setIntegral_chart_of_isCompact (a p) hcf (isCompact_closedBall _ (r p))
    ((closedBall_subset_ball (by linarith)).trans (hB.ball_subset_chartTarget p hp)) (fun q hq => ?_)]
  · have hfun : (fun x => 𝒜.localize (fun y => β p y * φ y) (a p) x * w (a p) x * (G.frame (a p)).volumeDensity x) =
        fun x => localizedPieceInChart 𝒜 a β φ p x * (w (a p) x * (G.frame (a p)).volumeDensity x) := by
      funext x; simp only [FiniteAtlas.localize, localizedPieceInChart, Function.comp_apply]; ring
    rw [hfun]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hadm.isOpen_chartTarget _).measurableSet
      (hB.ball_subset_chartTarget p hp) fun x hx => by
        rw [localizedPieceInChart_eq_zero_of_not_mem_closedBall hB φ hp hx.1 (fun h => hx.2 (closedBall_subset_ball (by linarith) h)),
          zero_mul]
  · rw [hadm.globalize_eq_apply_chart hcf.1 (𝒜.chartIndex q) q (hadm.mem_chart_chartIndex_source q)]
    simp only [FiniteAtlas.localize, Function.comp_apply, (𝒜.chart (𝒜.chartIndex q)).left_inv (hadm.mem_chart_chartIndex_source q)]
    rw [image_eq_zero_of_notMem_tsupport (f := β p) (x := q), zero_mul, zero_mul]
    intro ht
    exact hq ⟨𝒜.chart (a p) q, (hB.mem_closedBall_of_mem_tsupport p hp q ht).2, (𝒜.chart (a p)).left_inv (hB.mem_closedBall_of_mem_tsupport p hp q ht).1⟩

theorem integral_chartTarget_remainderAwayFrom_eq (hadm : 𝒜.IsAdmissible) {G : OrthonormalFrameMetric 𝒜} (hB : IsolatingBumpFamily 𝒜 S a r β) (φ : X → ℝ)
    {χ : Fin 𝒜.numCharts → X → ℝ} {w : 𝒜.LocalFamily ℝ} (b : Fin 𝒜.numCharts) :
    ∫ x in 𝒜.chartTarget b, χ b ((𝒜.chart b).symm x) * (𝒜.localize (remainderAwayFrom S β φ) b x * w b x) * (G.frame b).volumeDensity x =
      ∫ x in 𝒜.chartTargetOver (↑S)ᶜ b, remainderPieceInChart 𝒜 S β χ φ b x * (w b x * (G.frame b).volumeDensity x) := by
  have hfun : (fun x => χ b ((𝒜.chart b).symm x) * (𝒜.localize (remainderAwayFrom S β φ) b x * w b x) *
      (G.frame b).volumeDensity x) = fun x => remainderPieceInChart 𝒜 S β χ φ b x * (w b x * (G.frame b).volumeDensity x) := by
    funext x; simp only [FiniteAtlas.localize, remainderPieceInChart, Function.comp_apply]; ring
  rw [hfun]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hadm.isOpen_chartTarget _).measurableSet
    (fun x hx => hx.1) fun x hx => ?_
  have hS : (𝒜.chart b).symm x ∈ S := by
    by_contra h
    exact hx.2 ⟨hx.1, fun h' => h (Finset.mem_coe.mp h')⟩
  obtain ⟨N, hN, h0⟩ := exists_nhds_remainderAwayFrom_eq_zero hB φ hS
  simp only [remainderPieceInChart]
  rw [h0 _ (mem_of_mem_nhds hN), mul_zero, zero_mul]

theorem integral_eq_sum_localizedPiece_add_sum_remainder (hadm : 𝒜.IsAdmissible) {G : OrthonormalFrameMetric 𝒜} (hG : G.IntegralProperties) (hB : IsolatingBumpFamily 𝒜 S a r β) {φ : X → ℝ}
    (hφ : Continuous φ) {χ : Fin 𝒜.numCharts → X → ℝ} (hχ : 𝒜.IsPartitionOfUnity χ) {w : 𝒜.LocalFamily ℝ} (hw : 𝒜.IsContinuous w) :
    G.integral (fun b x => 𝒜.localize φ b x * w b x) =
      (∑ p ∈ S, ∫ x in Metric.ball (𝒜.chart (a p) p) (2 * r p),
        localizedPieceInChart 𝒜 a β φ p x * (w (a p) x * (G.frame (a p)).volumeDensity x)) +
      ∑ b, ∫ x in 𝒜.chartTargetOver (↑S)ᶜ b, remainderPieceInChart 𝒜 S β χ φ b x * (w b x * (G.frame b).volumeDensity x) := by
  set f : X → 𝒜.LocalFamily ℝ := fun p b x => 𝒜.localize (fun y => β p y * φ y) b x * w b x with hf
  have hfc : ∀ p ∈ S, 𝒜.IsContinuous (f p) := fun p hp =>
    isContinuous_localize_mul hadm (ψ := fun y => β p y * φ y) ((hB.continuous p hp).mul hφ) hw
  have hsplit : (fun b x => 𝒜.localize φ b x * w b x) =
      fun b x => (∑ p ∈ S, f p b x) + 𝒜.localize (remainderAwayFrom S β φ) b x * w b x := by
    funext b x; simp only [hf, FiniteAtlas.localize, Function.comp_apply, remainderAwayFrom]; rw [← Finset.sum_mul]; ring
  rw [hsplit, hG.integral_add (isContinuous_sum S hfc) (isContinuous_localize_mul hadm (continuous_remainderAwayFrom hB hφ) hw), hG.integral_finset_sum S hfc,
    hG.integral_eq_sum_partitionOfUnity hχ (isContinuous_localize_mul hadm (continuous_remainderAwayFrom hB hφ) hw)]
  congr 1
  · exact Finset.sum_congr rfl fun p hp => integral_localize_bump_mul_eq_integral_ball hadm hG hB hφ hw hp
  · exact Finset.sum_congr rfl fun b _ => integral_chartTarget_remainderAwayFrom_eq hadm hB φ b

end PointMassDecomposition
end MonopoleEquations
