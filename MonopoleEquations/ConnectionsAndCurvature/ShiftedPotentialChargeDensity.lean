import MonopoleEquations.ConnectionsAndCurvature.ShiftedPotential
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace PotentialExtensionOffFinset

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B B' : LiftedPrincipalBundle P 𝒜} {S : Finset X} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {ρ : ℝ}
  {σ : X → 𝒜.LocalFamily ℝ}

theorem mem_chartTargetOver_compl_of_mem_closedBall (h𝒜 : 𝒜.IsAdmissible) (hD : SeparatedChartBalls 𝒜 S ρ) {p : X} (hp : p ∈ S) {z : RealFourSpace}
    (hz : z ∈ closedBall (chartCenter 𝒜 p) (2 * ρ)) (hz' : z ≠ chartCenter 𝒜 p) : z ∈ 𝒜.chartTargetOver (↑S)ᶜ (𝒜.chartIndex p) := by
  have hzU := hD.closedBall_subset p hp hz
  refine ⟨hzU, fun hq => ?_⟩
  set q := (𝒜.chart (𝒜.chartIndex p)).symm z
  have hq' : q ∈ S := hq
  by_cases hqp : q = p
  · have hcU : chartCenter 𝒜 p ∈ 𝒜.chartTarget (𝒜.chartIndex p) :=
      hD.closedBall_subset p hp (mem_closedBall_self (by linarith [hD.radius_pos]))
    have : (𝒜.chart (𝒜.chartIndex p)).symm z = (𝒜.chart (𝒜.chartIndex p)).symm (chartCenter 𝒜 p) := by
      rw [show (𝒜.chart (𝒜.chartIndex p)).symm z = q from rfl, hqp]
      exact ((𝒜.chart (𝒜.chartIndex p)).left_inv (h𝒜.mem_chart_chartIndex_source p)).symm
    exact hz' (chart_symm_inj_of_mem hzU hcU this)
  · exact hD.not_mem_image_of_ne hp hq' hqp le_rfl le_rfl ⟨z, hz, rfl⟩
      (mem_chartClosedBallImage_self h𝒜 q (by linarith [hD.radius_pos]))

theorem topologicalChargeDensity_shiftedPotential_eq_of_forall_not_mem [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] (h𝒜 : 𝒜.IsAdmissible) (M : CompatibleMetric B) (hg : IsGaugeEquivOffFinset B B' S g)
    (hD : SeparatedChartBalls 𝒜 S ρ) (hσ : ∀ p ∈ S, IsChartBump 𝒜 p ρ (3 * ρ / 2) (σ p))
    {A A1 : Fin 𝒜.numCharts → GaugePotential r s} (hA : M.IsConnection A) (f : GaugeFactor r s) {b : Fin 𝒜.numCharts} {x : RealFourSpace}
    (hx : x ∈ 𝒜.chartTarget b) (h : ∀ p ∈ S, (𝒜.chart b).symm x ∉ chartClosedBallImage 𝒜 p (3 * ρ / 2)) :
    topologicalChargeDensity f (fieldStrength (M.frame b) (shiftedPotential M g A A1 (complementCutoff S σ) b) x) = topologicalChargeDensity f (fieldStrength (M.frame b) (A b) x) := by
  have hev := eventually_forall_not_mem_chartClosedBallImage hD hσ hx h
  have he : shiftedPotential M g A A1 (complementCutoff S σ) b =ᶠ[𝓝 x] gaugeTransformedPotential M g A b :=
    hev.mono fun y hy => shiftedPotential_eq_of_eq_one (complementCutoff_eq_one_of_forall_not_mem hσ hy.1 hy.2)
  rw [fieldStrength_congr_of_eventuallyEq he]
  have hxS : x ∈ 𝒜.chartTargetOver (↑S)ᶜ b := ⟨hx, fun hs => h _ hs (mem_chartClosedBallImage_self h𝒜 _ (by linarith [hD.radius_pos]))⟩
  exact topologicalChargeDensity_gaugeTransform (frame_isSmoothOn_chartTargetOver h𝒜 M b) (hg.contDiffOn b) (hg.mem_unitary b)
    ((hA.smooth b).mono Set.inter_subset_left) f hxS

theorem topologicalChargeDensity_eq_zero_of_eq_zero_on_closedBall {A : Fin 𝒜.numCharts → GaugePotential r s} {p : X}
    (hA0 : ∀ x ∈ closedBall (chartCenter 𝒜 p) (2 * ρ), A (𝒜.chartIndex p) x = 0) (e : Frame) (f : GaugeFactor r s)
    {z : RealFourSpace} (hz : z ∈ ball (chartCenter 𝒜 p) (2 * ρ)) : topologicalChargeDensity f (fieldStrength e (A (𝒜.chartIndex p)) z) = 0 := by
  have : A (𝒜.chartIndex p) =ᶠ[𝓝 z] 0 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact hA0 y (ball_subset_closedBall hy)
  rw [fieldStrength_eq_zero_of_eventuallyEq_zero this, topologicalChargeDensity_zero]

theorem shiftedPotential_eq_gaugeTransform_zero_of_mem_annulus (M : CompatibleMetric B) (hD : SeparatedChartBalls 𝒜 S ρ) (hσ : ∀ p ∈ S, IsChartBump 𝒜 p ρ (3 * ρ / 2) (σ p))
    {A A1 : Fin 𝒜.numCharts → GaugePotential r s} {p : X} (hp : p ∈ S)
    (hA0 : ∀ x ∈ closedBall (chartCenter 𝒜 p) (2 * ρ), A (𝒜.chartIndex p) x = 0) {z : RealFourSpace}
    (hz : z ∈ ball (chartCenter 𝒜 p) (2 * ρ)) (hz' : z ∉ closedBall (chartCenter 𝒜 p) (3 * ρ / 2)) :
    shiftedPotential M g A A1 (complementCutoff S σ) (𝒜.chartIndex p) z = gaugeTransform (M.frame (𝒜.chartIndex p)) (g (𝒜.chartIndex p)) 0 z := by
  rw [shiftedPotential_eq_of_eq_one (complementCutoff_eq_one_of_mem_annulus hD hσ hp hz hz')]
  exact gaugeTransform_congr_apply _ _ (hA0 z (ball_subset_closedBall hz))

theorem topologicalChargeDensity_shiftedPotential_eq_zero_of_mem_annulus [Fact ConnectionTransitionCovariance] [Fact FieldEquationTransitionCovariance] (h𝒜 : 𝒜.IsAdmissible) (M : CompatibleMetric B)
    (hg : IsGaugeEquivOffFinset B B' S g) (hD : SeparatedChartBalls 𝒜 S ρ) (hσ : ∀ p ∈ S, IsChartBump 𝒜 p ρ (3 * ρ / 2) (σ p))
    {A A1 : Fin 𝒜.numCharts → GaugePotential r s} {p : X} (hp : p ∈ S)
    (hA0 : ∀ x ∈ closedBall (chartCenter 𝒜 p) (2 * ρ), A (𝒜.chartIndex p) x = 0) (f : GaugeFactor r s) {z : RealFourSpace}
    (hz : z ∈ ball (chartCenter 𝒜 p) (2 * ρ)) (hz' : z ∉ closedBall (chartCenter 𝒜 p) (3 * ρ / 2)) :
    topologicalChargeDensity f (fieldStrength (M.frame (𝒜.chartIndex p)) (shiftedPotential M g A A1 (complementCutoff S σ) (𝒜.chartIndex p)) z) = 0 := by
  have hO : IsOpen (ball (chartCenter 𝒜 p) (2 * ρ) ∩ (closedBall (chartCenter 𝒜 p) (3 * ρ / 2))ᶜ) :=
    isOpen_ball.inter isClosed_closedBall.isOpen_compl
  have he : shiftedPotential M g A A1 (complementCutoff S σ) (𝒜.chartIndex p) =ᶠ[𝓝 z]
      gaugeTransform (M.frame (𝒜.chartIndex p)) (g (𝒜.chartIndex p)) 0 := by
    filter_upwards [hO.mem_nhds ⟨hz, hz'⟩] with y hy
    exact shiftedPotential_eq_gaugeTransform_zero_of_mem_annulus M hD hσ hp hA0 hy.1 hy.2
  rw [fieldStrength_congr_of_eventuallyEq he]
  have hzne : z ≠ chartCenter 𝒜 p := fun h => hz' (h ▸ mem_closedBall_self (by linarith [hD.radius_pos]))
  have hzS := mem_chartTargetOver_compl_of_mem_closedBall h𝒜 hD hp (ball_subset_closedBall hz) hzne
  have h0 : ContDiffOn ℝ ∞ (0 : GaugePotential r s) (𝒜.chartTargetOver (↑S)ᶜ (𝒜.chartIndex p)) := contDiffOn_const
  rw [topologicalChargeDensity_gaugeTransform (frame_isSmoothOn_chartTargetOver h𝒜 M _) (hg.contDiffOn _) (hg.mem_unitary _) h0 f hzS,
    fieldStrength_eq_zero_of_eventuallyEq_zero Filter.EventuallyEq.rfl, topologicalChargeDensity_zero]

end PotentialExtensionOffFinset
end MonopoleEquations
