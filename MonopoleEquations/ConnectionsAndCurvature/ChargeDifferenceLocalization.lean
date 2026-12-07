import MonopoleEquations.ConnectionsAndCurvature.ShiftedPotentialChargeDensity
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace PotentialExtensionOffFinset

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B B' : LiftedPrincipalBundle P 𝒜}

structure ExtensionHypotheses (M : CompatibleMetric B) (hS : HasSameSpinTransitions B B') (S : Finset X) (g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)) (ρ : ℝ)
    (A A1 : Fin 𝒜.numCharts → GaugePotential r s) (σ1 σ2 : X → 𝒜.LocalFamily ℝ) : Prop where
  atlas_isAdmissible : 𝒜.IsAdmissible
  rep_isQuaternionicUnitary : P.IsQuaternionicUnitary
  isGaugeEquivOffFinset : IsGaugeEquivOffFinset B B' S g
  separatedChartBalls : SeparatedChartBalls 𝒜 S ρ
  firstPotential_isConnection : M.IsConnection A
  potential_eq_zero_near : ∀ p ∈ S, ∀ x ∈ closedBall (chartCenter 𝒜 p) (2 * ρ), A (𝒜.chartIndex p) x = 0
  secondPotential_isConnection : (M.ofSameSpinTransitions hS).IsConnection A1
  isChartBump_inner : ∀ p ∈ S, IsChartBump 𝒜 p ρ (3 * ρ / 2) (σ1 p)
  isChartBump_outer : ∀ p ∈ S, IsChartBump 𝒜 p (3 * ρ / 2) (7 * ρ / 4) (σ2 p)

variable {M : CompatibleMetric B} {hS : HasSameSpinTransitions B B'} {S : Finset X} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {ρ : ℝ}
  {A A1 : Fin 𝒜.numCharts → GaugePotential r s} {σ1 σ2 : X → 𝒜.LocalFamily ℝ}

theorem ExtensionHypotheses.isConnection_shiftedPotential [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact HasSmoothOperations]
    (C : ExtensionHypotheses M hS S g ρ A A1 σ1 σ2) : (M.ofSameSpinTransitions hS).IsConnection (shiftedPotential M g A A1 (complementCutoff S σ1)) :=
  shiftedPotential_isConnection C.rep_isQuaternionicUnitary C.atlas_isAdmissible M hS C.isGaugeEquivOffFinset C.firstPotential_isConnection C.secondPotential_isConnection (complementCutoff_isSmooth C.isChartBump_inner) (complementCutoff_isCompatible C.isChartBump_inner)
    (fun _ _ hx hxS => complementCutoff_eventuallyEq_zero_of_symm_mem C.atlas_isAdmissible C.separatedChartBalls C.isChartBump_inner hx hxS)

theorem integral_congr_of_frame_eq [MeasurableSpace X] {G G' : OrthonormalFrameMetric 𝒜} (h : G.frame = G'.frame) (F : 𝒜.LocalFamily ℝ) :
    G.integral F = G'.integral F := by
  unfold OrthonormalFrameMetric.integral OrthonormalFrameMetric.frameVolumeMeasure; rw [h]

theorem ofSameSpinTransitions_frameGeometry_frame (M : CompatibleMetric B) (hS : HasSameSpinTransitions B B') : (M.ofSameSpinTransitions hS).frameGeometry.frame = M.frameGeometry.frame := rfl

theorem integral_frameGeometry_ofSameSpinTransitions [MeasurableSpace X] (F : 𝒜.LocalFamily ℝ) : (M.ofSameSpinTransitions hS).frameGeometry.integral F = M.frameGeometry.integral F :=
  integral_congr_of_frame_eq (G := (M.ofSameSpinTransitions hS).frameGeometry) (G' := M.frameGeometry) (ofSameSpinTransitions_frameGeometry_frame M hS) F

theorem ExtensionHypotheses.integral_sub_eq_sum_integral_ball [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact HasSmoothOperations] [Fact FieldEquationTransitionCovariance]
    [Fact IntegralPropertiesHold] [MeasurableSpace X] [BorelSpace X] (C : ExtensionHypotheses M hS S g ρ A A1 σ1 σ2)
    (f : GaugeFactor r s) :
    M.frameGeometry.integral (fun b x => topologicalChargeDensity f (fieldStrength (M.frame b) (shiftedPotential M g A A1 (complementCutoff S σ1) b) x) -
      topologicalChargeDensity f (fieldStrength (M.frame b) (A b) x)) =
    ∑ p ∈ S, ∫ z in ball (chartCenter 𝒜 p) (2 * ρ),
      topologicalChargeDensity f (fieldStrength (M.frame (𝒜.chartIndex p)) (shiftedPotential M g A A1 (complementCutoff S σ1) (𝒜.chartIndex p)) z) *
        (M.frame (𝒜.chartIndex p)).volumeDensity z := by
  set A' := shiftedPotential M g A A1 (complementCutoff S σ1)
  set D' : 𝒜.LocalFamily ℝ := fun b x => topologicalChargeDensity f (fieldStrength (M.frame b) (A' b) x)
  set D : 𝒜.LocalFamily ℝ := fun b x => topologicalChargeDensity f (fieldStrength (M.frame b) (A b) x)
  have hρ := C.separatedChartBalls.radius_pos
  have MA := (Fact.out (p := IntegralPropertiesHold)) M.frameGeometry
  have hD' : 𝒜.IsContinuous D' := ((Fact.out (p := HasSmoothOperations)) (M.ofSameSpinTransitions hS) 0 C.rep_isQuaternionicUnitary).isContinuous_topologicalChargeDensity C.isConnection_shiftedPotential f
  have hDc : 𝒜.IsContinuous D := ((Fact.out (p := HasSmoothOperations)) M 0 C.rep_isQuaternionicUnitary).isContinuous_topologicalChargeDensity C.firstPotential_isConnection f
  have hE : ∀ p ∈ S, 𝒜.IsContinuous fun b x => σ2 p b x * (D' b x - D b x) := fun p hp =>
    ⟨fun a b x hx => by
      simp only; rw [(C.isChartBump_outer p hp).isCompatible a b x hx, hD'.1 a b x hx, hDc.1 a b x hx],
     fun b => ((C.isChartBump_outer p hp).isSmoothSection.1 b).continuousOn.mul ((hD'.2 b).sub (hDc.2 b))⟩
  have h1 : 𝒜.EqOnTargets (fun b x => D' b x - D b x)
      (fun b x => ∑ p ∈ S, σ2 p b x * (D' b x - D b x)) := by
    intro b x hx
    by_cases h : ∃ q ∈ S, (𝒜.chart b).symm x ∈ chartClosedBallImage 𝒜 q (3 * ρ / 2)
    · obtain ⟨q, hq, hxq⟩ := h
      have h1 : σ2 q b x = 1 := (C.isChartBump_outer q hq).apply_eq_one_of_mem_image (C.separatedChartBalls.closedBall_subset_of_le hq (by linarith)) hx hxq
      simp only
      rw [Finset.sum_eq_single q (fun p hp hpq => by
        rw [(C.isChartBump_outer p hp).eq_zero_of_not_mem_image b x hx (C.separatedChartBalls.not_mem_image_of_ne hq hp hpq (by linarith) (by linarith) hxq),
          zero_mul]) (fun h' => (h' hq).elim), h1, one_mul]
    · push Not at h
      have : D' b x = D b x := topologicalChargeDensity_shiftedPotential_eq_of_forall_not_mem C.atlas_isAdmissible M C.isGaugeEquivOffFinset C.separatedChartBalls C.isChartBump_inner C.firstPotential_isConnection f hx h
      simp [this]
  rw [MA.integral_congr h1, MA.integral_finset_sum S hE]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hK : closedBall (chartCenter 𝒜 p) (7 * ρ / 4) ⊆ 𝒜.chartTarget (𝒜.chartIndex p) := C.separatedChartBalls.closedBall_subset_of_le hp (by linarith)
  have hUa : ball (chartCenter 𝒜 p) (2 * ρ) ⊆ 𝒜.chartTarget (𝒜.chartIndex p) :=
    ball_subset_closedBall.trans (C.separatedChartBalls.closedBall_subset p hp)
  rw [MA.int_eq_setIntegral_chart_of_isCompact (𝒜.chartIndex p) (hE p hp) (isCompact_closedBall _ _) hK (fun P hP => by
    have hPs := C.atlas_isAdmissible.mem_chart_chartIndex_source P
    have hx := (𝒜.chart (𝒜.chartIndex P)).map_source hPs
    simp only [FiniteAtlas.globalize]
    rw [(C.isChartBump_outer p hp).eq_zero_of_not_mem_image _ _ hx (by rw [(𝒜.chart (𝒜.chartIndex P)).left_inv hPs]; exact hP), zero_mul])]
  have hind : ∫ z in 𝒜.chartTarget (𝒜.chartIndex p), (ball (chartCenter 𝒜 p) (2 * ρ)).indicator
      (fun z => D' (𝒜.chartIndex p) z * (M.frame (𝒜.chartIndex p)).volumeDensity z) z =
      ∫ z in ball (chartCenter 𝒜 p) (2 * ρ), D' (𝒜.chartIndex p) z * (M.frame (𝒜.chartIndex p)).volumeDensity z := by
    rw [setIntegral_indicator measurableSet_ball, Set.inter_eq_right.mpr hUa]
  rw [← hind]
  refine setIntegral_congr_fun (C.atlas_isAdmissible.isOpen_chartTarget _).measurableSet fun z hz => ?_
  change _ * (M.frame (𝒜.chartIndex p)).volumeDensity z = _
  by_cases hz1 : z ∈ closedBall (chartCenter 𝒜 p) (3 * ρ / 2)
  · have hzb : z ∈ ball (chartCenter 𝒜 p) (2 * ρ) := closedBall_subset_ball (by linarith) hz1
    have e1 : σ2 p (𝒜.chartIndex p) z = 1 := (C.isChartBump_outer p hp).eq_one_of_mem_closedBall z hz1
    have e2 : D (𝒜.chartIndex p) z = 0 := topologicalChargeDensity_eq_zero_of_eq_zero_on_closedBall (C.potential_eq_zero_near p hp) _ f hzb
    simp only [Set.indicator_of_mem hzb, e1, e2]; ring
  · by_cases hzb : z ∈ ball (chartCenter 𝒜 p) (2 * ρ)
    · have e2 : D (𝒜.chartIndex p) z = 0 := topologicalChargeDensity_eq_zero_of_eq_zero_on_closedBall (C.potential_eq_zero_near p hp) _ f hzb
      have e3 : D' (𝒜.chartIndex p) z = 0 := topologicalChargeDensity_shiftedPotential_eq_zero_of_mem_annulus C.atlas_isAdmissible M C.isGaugeEquivOffFinset C.separatedChartBalls C.isChartBump_inner hp (C.potential_eq_zero_near p hp) f hzb hz1
      have e3' : D' (𝒜.chartIndex p) z = 0 := e3
      simp [Set.indicator_of_mem hzb, e2, e3']
    · have e1 : σ2 p (𝒜.chartIndex p) z = 0 := (C.isChartBump_outer p hp).eq_zero_of_not_mem_ball z hz fun h =>
        hzb (ball_subset_ball (by linarith) h)
      simp [Set.indicator_of_notMem hzb, e1]

end PotentialExtensionOffFinset
end MonopoleEquations
