import MonopoleEquations.ConnectionsAndCurvature.ChargeDensityGaugeInvariance
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace PotentialExtensionOffFinset

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X}

def chartCenter (𝒜 : FiniteAtlas X) (p : X) : RealFourSpace := 𝒜.chart (𝒜.chartIndex p) p

def chartClosedBallImage (𝒜 : FiniteAtlas X) (p : X) (R : ℝ) : Set X := (𝒜.chart (𝒜.chartIndex p)).symm '' closedBall (chartCenter 𝒜 p) R

theorem mem_overlap_of_chart_symm_mem_image {a b : Fin 𝒜.numCharts} {K : Set RealFourSpace} (hK : K ⊆ 𝒜.chartTarget a) {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget b)
    (hp : (𝒜.chart b).symm x ∈ (𝒜.chart a).symm '' K) :
    x ∈ 𝒜.overlap b a ∧ 𝒜.transition b a x ∈ K ∧ (𝒜.chart b).symm x = (𝒜.chart a).symm (𝒜.transition b a x) := by
  obtain ⟨w, hw, hwx⟩ := hp
  have hws : (𝒜.chart a).symm w ∈ (𝒜.chart a).source := (𝒜.chart a).map_target (hK hw)
  have hψ : 𝒜.transition b a x = w := by
    simp only [FiniteAtlas.transition, Function.comp, ← hwx]; exact (𝒜.chart a).right_inv (hK hw)
  refine ⟨⟨hx, ?_⟩, hψ ▸ hw, by rw [hψ, hwx]⟩
  show (𝒜.chart b).symm x ∈ (𝒜.chart a).source
  rw [← hwx]; exact hws

theorem chart_symm_mem_image_of_mem_overlap {a b : Fin 𝒜.numCharts} {K : Set RealFourSpace} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap b a)
    (hK : 𝒜.transition b a x ∈ K) : (𝒜.chart b).symm x ∈ (𝒜.chart a).symm '' K :=
  ⟨_, hK, (𝒜.chart a).left_inv hx.2⟩

theorem chart_symm_transition {a b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.overlap b a) :
    (𝒜.chart a).symm (𝒜.transition b a x) = (𝒜.chart b).symm x := (𝒜.chart a).left_inv hx.2

theorem mem_chartClosedBallImage_self (h𝒜 : 𝒜.IsAdmissible) (p : X) {R : ℝ} (hR : 0 ≤ R) : p ∈ chartClosedBallImage 𝒜 p R :=
  ⟨chartCenter 𝒜 p, mem_closedBall_self hR, (𝒜.chart (𝒜.chartIndex p)).left_inv (h𝒜.mem_chart_chartIndex_source p)⟩

theorem chartClosedBallImage_mono (p : X) {R R' : ℝ} (h : R ≤ R') : chartClosedBallImage 𝒜 p R ⊆ chartClosedBallImage 𝒜 p R' :=
  Set.image_mono (closedBall_subset_closedBall h)

theorem chart_symm_inj_of_mem {a : Fin 𝒜.numCharts} {z w : RealFourSpace} (hz : z ∈ 𝒜.chartTarget a) (hw : w ∈ 𝒜.chartTarget a)
    (h : (𝒜.chart a).symm z = (𝒜.chart a).symm w) : z = w := by
  rw [← (𝒜.chart a).right_inv hz, ← (𝒜.chart a).right_inv hw, h]
end

section
variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X}

structure IsChartBump (𝒜 : FiniteAtlas X) (p : X) (r1 r2 : ℝ) (σ : 𝒜.LocalFamily ℝ) : Prop where
  isSmoothSection : (TransitionCocycle.trivial 𝒜 ℝ).IsSmoothSection σ
  eq_one_of_mem_closedBall : ∀ x ∈ closedBall (chartCenter 𝒜 p) r1, σ (𝒜.chartIndex p) x = 1
  eq_zero_of_not_mem_ball : ∀ x ∈ 𝒜.chartTarget (𝒜.chartIndex p), x ∉ ball (chartCenter 𝒜 p) r2 → σ (𝒜.chartIndex p) x = 0
  eq_zero_of_not_mem_image : ∀ b, ∀ x ∈ 𝒜.chartTarget b, (𝒜.chart b).symm x ∉ chartClosedBallImage 𝒜 p r2 → σ b x = 0

theorem exists_isChartBump [Fact HasSmoothSectionCalculus] (G : OrthonormalFrameMetric 𝒜) (p : X) {r1 r2 : ℝ} (h1 : 0 < r1)
    (h12 : r1 < r2) (hK : closedBall (chartCenter 𝒜 p) r2 ⊆ 𝒜.chartTarget (𝒜.chartIndex p)) :
    ∃ σ, IsChartBump 𝒜 p r1 r2 σ := by
  let β : ContDiffBump (chartCenter 𝒜 p) := ⟨r1, r2, h1, h12⟩
  have hC := (Fact.out (p := HasSmoothSectionCalculus)) G (TransitionCocycle.trivial 𝒜 ℝ) (TransitionCocycle.trivial 𝒜 ℝ)
  obtain ⟨σ, hs, heq, hz⟩ := hC.exists_isSmoothSection_extend_zero hC.trivial_isOrthogonalCocycle (𝒜.chartIndex p) (u := fun x => β x)
    β.contDiff.contDiffOn (isCompact_closedBall _ _) hK (fun x _ hx => by
      apply β.zero_of_le_dist
      have : r2 < dist x (chartCenter 𝒜 p) := by simpa [mem_closedBall, not_le] using hx
      exact this.le)
  refine ⟨σ, hs, fun x hx => ?_, fun x hx hb => ?_, hz⟩
  · rw [heq (hK (closedBall_subset_closedBall h12.le hx))]; exact β.one_of_mem_closedBall hx
  · rw [heq hx]; apply β.zero_of_le_dist; simpa [mem_ball, not_lt] using hb

theorem IsChartBump.apply_eq_apply_transition {p : X} {r1 r2 : ℝ} {σ : 𝒜.LocalFamily ℝ} (h : IsChartBump 𝒜 p r1 r2 σ) {b : Fin 𝒜.numCharts}
    {x : RealFourSpace} (hx : x ∈ 𝒜.overlap b (𝒜.chartIndex p)) : σ b x = σ (𝒜.chartIndex p) (𝒜.transition b (𝒜.chartIndex p) x) := by
  have := h.isSmoothSection.2 b (𝒜.chartIndex p) x hx
  simpa [TransitionCocycle.trivial] using this

theorem IsChartBump.isCompatible {p : X} {r1 r2 : ℝ} {σ : 𝒜.LocalFamily ℝ} (h : IsChartBump 𝒜 p r1 r2 σ) : 𝒜.IsCompatible σ :=
  fun a b x hx => by simpa [TransitionCocycle.trivial] using h.isSmoothSection.2 a b x hx

theorem IsChartBump.apply_eq_one_of_mem_image {p : X} {r1 r2 : ℝ} {σ : 𝒜.LocalFamily ℝ} (h : IsChartBump 𝒜 p r1 r2 σ)
    (hK : closedBall (chartCenter 𝒜 p) r1 ⊆ 𝒜.chartTarget (𝒜.chartIndex p)) {b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget b)
    (hp : (𝒜.chart b).symm x ∈ chartClosedBallImage 𝒜 p r1) : σ b x = 1 := by
  obtain ⟨hov, hψ, -⟩ := mem_overlap_of_chart_symm_mem_image hK hx hp
  rw [h.apply_eq_apply_transition hov]; exact h.eq_one_of_mem_closedBall _ hψ
end

end PotentialExtensionOffFinset
end MonopoleEquations
