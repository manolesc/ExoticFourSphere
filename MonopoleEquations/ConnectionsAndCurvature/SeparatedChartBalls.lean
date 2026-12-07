import MonopoleEquations.ConnectionsAndCurvature.ChartBumpFunctions
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace PotentialExtensionOffFinset

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X}

structure SeparatedChartBalls (𝒜 : FiniteAtlas X) (S : Finset X) (ρ : ℝ) : Prop where
  radius_pos : 0 < ρ
  closedBall_subset : ∀ p ∈ S, closedBall (chartCenter 𝒜 p) (2 * ρ) ⊆ 𝒜.chartTarget (𝒜.chartIndex p)
  disjoint_chartClosedBallImage : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (chartClosedBallImage 𝒜 p (2 * ρ)) (chartClosedBallImage 𝒜 q (2 * ρ))

def complementCutoff (S : Finset X) (σ : X → 𝒜.LocalFamily ℝ) : 𝒜.LocalFamily ℝ := fun b x => 1 - ∑ p ∈ S, σ p b x

variable {S : Finset X} {ρ : ℝ} {σ : X → 𝒜.LocalFamily ℝ}

theorem SeparatedChartBalls.closedBall_subset_of_le (hD : SeparatedChartBalls 𝒜 S ρ) {p : X} (hp : p ∈ S) {R : ℝ} (hR : R ≤ 2 * ρ) :
    closedBall (chartCenter 𝒜 p) R ⊆ 𝒜.chartTarget (𝒜.chartIndex p) :=
  (closedBall_subset_closedBall hR).trans (hD.closedBall_subset p hp)

theorem SeparatedChartBalls.not_mem_image_of_ne (hD : SeparatedChartBalls 𝒜 S ρ) {p q : X} (hp : p ∈ S) (hq : q ∈ S) (hpq : q ≠ p)
    {R R' : ℝ} (hR : R ≤ 2 * ρ) (hR' : R' ≤ 2 * ρ) {y : X} (hy : y ∈ chartClosedBallImage 𝒜 p R) :
    y ∉ chartClosedBallImage 𝒜 q R' := fun hy' =>
  Set.disjoint_left.mp (hD.disjoint_chartClosedBallImage p hp q hq hpq.symm) (chartClosedBallImage_mono p hR hy) (chartClosedBallImage_mono q hR' hy')

theorem complementCutoff_eq_one_of_forall_not_mem (hσ : ∀ p ∈ S, IsChartBump 𝒜 p ρ (3 * ρ / 2) (σ p)) {b : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget b) (h : ∀ p ∈ S, (𝒜.chart b).symm x ∉ chartClosedBallImage 𝒜 p (3 * ρ / 2)) : complementCutoff S σ b x = 1 := by
  simp only [complementCutoff]
  rw [Finset.sum_eq_zero fun p hp => (hσ p hp).eq_zero_of_not_mem_image b x hx (h p hp)]; simp

theorem complementCutoff_eq_zero_of_mem (hD : SeparatedChartBalls 𝒜 S ρ) (hσ : ∀ p ∈ S, IsChartBump 𝒜 p ρ (3 * ρ / 2) (σ p)) {p : X}
    (hp : p ∈ S) {b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget b) (h : (𝒜.chart b).symm x ∈ chartClosedBallImage 𝒜 p ρ) :
    complementCutoff S σ b x = 0 := by
  have h1 : σ p b x = 1 := (hσ p hp).apply_eq_one_of_mem_image (hD.closedBall_subset_of_le hp (by linarith [hD.radius_pos])) hx h
  simp only [complementCutoff]
  rw [Finset.sum_eq_single p (fun q hq hqp => (hσ q hq).eq_zero_of_not_mem_image b x hx
    (hD.not_mem_image_of_ne hp hq hqp (by linarith [hD.radius_pos]) (by linarith [hD.radius_pos]) h)) (fun h' => (h' hp).elim), h1]
  simp

theorem complementCutoff_isCompatible (hσ : ∀ p ∈ S, IsChartBump 𝒜 p ρ (3 * ρ / 2) (σ p)) : 𝒜.IsCompatible (complementCutoff S σ) :=
  fun a b x hx => by
    simp only [complementCutoff]
    rw [Finset.sum_congr rfl fun p hp => (hσ p hp).isCompatible a b x hx]

theorem complementCutoff_isSmooth (hσ : ∀ p ∈ S, IsChartBump 𝒜 p ρ (3 * ρ / 2) (σ p)) : 𝒜.IsSmooth (complementCutoff S σ) := fun b =>
  contDiffOn_const.sub (ContDiffOn.sum fun p hp => (hσ p hp).isSmoothSection.1 b)

theorem complementCutoff_eq_one_of_mem_annulus (hD : SeparatedChartBalls 𝒜 S ρ) (hσ : ∀ p ∈ S, IsChartBump 𝒜 p ρ (3 * ρ / 2) (σ p)) {p : X}
    (hp : p ∈ S) {z : RealFourSpace} (hz : z ∈ ball (chartCenter 𝒜 p) (2 * ρ))
    (hz' : z ∉ closedBall (chartCenter 𝒜 p) (3 * ρ / 2)) : complementCutoff S σ (𝒜.chartIndex p) z = 1 := by
  have hzU : z ∈ 𝒜.chartTarget (𝒜.chartIndex p) := hD.closedBall_subset p hp (ball_subset_closedBall hz)
  have hzi : (𝒜.chart (𝒜.chartIndex p)).symm z ∈ chartClosedBallImage 𝒜 p (2 * ρ) := ⟨z, ball_subset_closedBall hz, rfl⟩
  refine complementCutoff_eq_one_of_forall_not_mem hσ hzU fun q hq => ?_
  by_cases hqp : q = p
  · subst hqp
    rintro ⟨w, hw, hwz⟩
    have hwU : w ∈ 𝒜.chartTarget (𝒜.chartIndex q) := hD.closedBall_subset_of_le hq (by linarith [hD.radius_pos]) hw
    exact hz' (chart_symm_inj_of_mem hzU hwU hwz.symm ▸ hw)
  · exact hD.not_mem_image_of_ne hp hq hqp le_rfl (by linarith [hD.radius_pos]) hzi

theorem complementCutoff_eventuallyEq_zero_of_symm_mem (h𝒜 : 𝒜.IsAdmissible) (hD : SeparatedChartBalls 𝒜 S ρ) (hσ : ∀ p ∈ S, IsChartBump 𝒜 p ρ (3 * ρ / 2) (σ p))
    {b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget b) (hS : (𝒜.chart b).symm x ∈ S) :
    complementCutoff S σ b =ᶠ[𝓝 x] 0 := by
  set p := (𝒜.chart b).symm x
  have hov : x ∈ 𝒜.overlap b (𝒜.chartIndex p) := ⟨hx, h𝒜.mem_chart_chartIndex_source p⟩
  have hψx : 𝒜.transition b (𝒜.chartIndex p) x = chartCenter 𝒜 p := rfl
  have hO : 𝒜.overlap b (𝒜.chartIndex p) ∈ 𝓝 x := (h𝒜.isOpen_overlap _ _).mem_nhds hov
  have hc : ContinuousAt (𝒜.transition b (𝒜.chartIndex p)) x :=
    ((h𝒜.contDiffOn_transition b (𝒜.chartIndex p)).continuousOn).continuousAt hO
  have hB : 𝒜.transition b (𝒜.chartIndex p) ⁻¹' ball (chartCenter 𝒜 p) ρ ∈ 𝓝 x :=
    hc.preimage_mem_nhds (hψx ▸ ball_mem_nhds _ hD.radius_pos)
  filter_upwards [hO, hB] with y hy hyB
  exact complementCutoff_eq_zero_of_mem hD hσ hS (h𝒜.overlap_subset _ _ hy) (chart_symm_mem_image_of_mem_overlap hy (ball_subset_closedBall hyB))

theorem isClosed_biUnion_chartClosedBallImage (hD : SeparatedChartBalls 𝒜 S ρ) {R : ℝ} (hR : R ≤ 2 * ρ) :
    IsClosed (⋃ p ∈ S, chartClosedBallImage 𝒜 p R) := by
  refine isClosed_biUnion_finset fun p hp => ?_
  exact ((isCompact_closedBall _ _).image_of_continuousOn
    ((𝒜.chart (𝒜.chartIndex p)).continuousOn_symm.mono (hD.closedBall_subset_of_le hp hR))).isClosed

theorem eventually_forall_not_mem_chartClosedBallImage (hD : SeparatedChartBalls 𝒜 S ρ) (hσ : ∀ p ∈ S, IsChartBump 𝒜 p ρ (3 * ρ / 2) (σ p))
    {b : Fin 𝒜.numCharts} {x : RealFourSpace} (hx : x ∈ 𝒜.chartTarget b) (h : ∀ p ∈ S, (𝒜.chart b).symm x ∉ chartClosedBallImage 𝒜 p (3 * ρ / 2)) :
    ∀ᶠ y in 𝓝 x, y ∈ 𝒜.chartTarget b ∧ ∀ p ∈ S, (𝒜.chart b).symm y ∉ chartClosedBallImage 𝒜 p (3 * ρ / 2) := by
  have hC := isClosed_biUnion_chartClosedBallImage (R := 3 * ρ / 2) hD (by linarith [hD.radius_pos])
  have hopen := (𝒜.chart b).isOpen_inter_preimage_symm hC.isOpen_compl
  have hmem : x ∈ (𝒜.chart b).target ∩ (𝒜.chart b).symm ⁻¹' (⋃ p ∈ S, chartClosedBallImage 𝒜 p (3 * ρ / 2))ᶜ :=
    ⟨hx, by simpa using h⟩
  filter_upwards [hopen.mem_nhds hmem] with y hy
  exact ⟨hy.1, by simpa using hy.2⟩

end PotentialExtensionOffFinset
end MonopoleEquations
