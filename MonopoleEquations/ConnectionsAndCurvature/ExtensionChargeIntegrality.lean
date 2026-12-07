import MonopoleEquations.ConnectionsAndCurvature.ChargeDifferenceLocalization
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace PotentialExtensionOffFinset

variable {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] [T2Space X] [CompactSpace X]
  [IsManifold (𝓡 4) ∞ X] {𝒜 : FiniteAtlas X}
  {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {P : QuaternionicRepresentation r s V} {B B' : LiftedPrincipalBundle P 𝒜}
  {M : CompatibleMetric B} {hS : HasSameSpinTransitions B B'} {S : Finset X} {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {ρ : ℝ}
  {A A1 : Fin 𝒜.numCharts → GaugePotential r s} {σ1 σ2 : X → 𝒜.LocalFamily ℝ}

theorem ExtensionHypotheses.exists_int_integral_ball_eq [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact HasSmoothOperations] [Fact FieldEquationTransitionCovariance]
    [Fact FieldStrengthChangeOfFrame] [Fact TopologicalChargeDensityFormulas] [Fact FlatChargeIntegrality] (C : ExtensionHypotheses M hS S g ρ A A1 σ1 σ2) (f : GaugeFactor r s)
    {p : X} (hp : p ∈ S) : ∃ n : ℤ, (f.isRight → n = 0) ∧
      ∫ z in ball (chartCenter 𝒜 p) (2 * ρ),
        topologicalChargeDensity f (fieldStrength (M.frame (𝒜.chartIndex p)) (shiftedPotential M g A A1 (complementCutoff S σ1) (𝒜.chartIndex p)) z) *
          (M.frame (𝒜.chartIndex p)).volumeDensity z = 8 * Real.pi ^ 2 * n := by
  set a := 𝒜.chartIndex p
  set A' := shiftedPotential M g A A1 (complementCutoff S σ1)
  have hρ := C.separatedChartBalls.radius_pos
  have he : (M.frame a).IsSmoothOn (𝒜.chartTarget a) := M.frame_isSmoothOn a
  have hUa : ball (chartCenter 𝒜 p) (2 * ρ) ⊆ 𝒜.chartTarget a := ball_subset_closedBall.trans (C.separatedChartBalls.closedBall_subset p hp)
  have hA' : ContDiffOn ℝ ∞ (A' a) (𝒜.chartTarget a) := C.isConnection_shiftedPotential.smooth a
  have heΩ := he.mono isOpen_ball hUa
  have hR := ((Fact.out (p := FieldStrengthChangeOfFrame)) heΩ (Frame.isSmoothOn_flat isOpen_ball) (hA'.mono hUa)).1
  have hsub : ball (chartCenter 𝒜 p) (2 * ρ) \ closedBall (chartCenter 𝒜 p) (3 * ρ / 2) ⊆ 𝒜.chartTargetOver (↑S)ᶜ a :=
    fun z hz => mem_chartTargetOver_compl_of_mem_closedBall C.atlas_isAdmissible C.separatedChartBalls hp (ball_subset_closedBall hz.1)
      (fun h => hz.2 (h ▸ mem_closedBall_self (by linarith)))
  have hU : IsSmoothUnitaryOn (g a) (ball (chartCenter 𝒜 p) (2 * ρ) \ closedBall (chartCenter 𝒜 p) (3 * ρ / 2)) :=
    ⟨(C.isGaugeEquivOffFinset.contDiffOn a).mono hsub, fun z hz => C.isGaugeEquivOffFinset.mem_unitary a z (hsub hz)⟩
  have hEq : Set.EqOn (changeFrame (M.frame a) Frame.flat (A' a)) (gaugeTransform Frame.flat (g a) 0)
      (ball (chartCenter 𝒜 p) (2 * ρ) \ closedBall (chartCenter 𝒜 p) (3 * ρ / 2)) := fun z hz => by
    have h1 : A' a z = gaugeTransform (M.frame a) (g a) 0 z := shiftedPotential_eq_gaugeTransform_zero_of_mem_annulus (g := g) (A1 := A1) M C.separatedChartBalls C.isChartBump_inner hp (C.potential_eq_zero_near p hp) hz.1 hz.2
    have h2 : changeFrame (M.frame a) Frame.flat (A' a) z =
        changeFrame (M.frame a) Frame.flat (gaugeTransform (M.frame a) (g a) 0) z := by
      simp only [changeFrame]; rw [h1]
    rw [h2]; exact changeFrame_flat_gaugeTransform_zero he (g a) (hUa hz.1)
  obtain ⟨n, hn, hI⟩ := (Fact.out (p := FlatChargeIntegrality)) r s _ _ _ (g a) f isOpen_ball
    (isCompact_closedBall _ _) (closedBall_subset_ball (by linarith)) hR hU hEq
  refine ⟨(if 0 < (M.frame a (chartCenter 𝒜 p)).det then 1 else -1) * n, fun h => by simp [hn h], ?_⟩
  have hc : ∀ z ∈ ball (chartCenter 𝒜 p) (2 * ρ),
      topologicalChargeDensity f (fieldStrength (M.frame a) (A' a) z) * (M.frame a).volumeDensity z =
        (if 0 < (M.frame a (chartCenter 𝒜 p)).det then 1 else -1) *
          flatTopologicalChargeDensity f (changeFrame (M.frame a) Frame.flat (A' a)) z := fun z hz => by
    rw [topologicalChargeDensity_mul_volumeDensity he hA' f (hUa hz)]
    by_cases h1 : 0 < (M.frame a z).det
    · rw [if_pos h1, if_pos ((det_pos_iff_of_ball_subset he hUa hz).mp h1)]
    · rw [if_neg h1, if_neg (fun h => h1 ((det_pos_iff_of_ball_subset he hUa hz).mpr h))]
  rw [setIntegral_congr_fun measurableSet_ball hc, integral_const_mul, hI]
  split_ifs <;> push_cast <;> ring

theorem ExtensionHypotheses.exists_int_topologicalCharge_eq_add [Fact ConnectionTransitionCovariance] [Fact TransitionGroupoidLaws] [Fact HasSmoothOperations] [Fact FieldEquationTransitionCovariance]
    [Fact FieldStrengthChangeOfFrame] [Fact TopologicalChargeDensityFormulas] [Fact FlatChargeIntegrality] [Fact IntegralPropertiesHold] [MeasurableSpace X] [BorelSpace X]
    (C : ExtensionHypotheses M hS S g ρ A A1 σ1 σ2) (f : GaugeFactor r s) : ∃ n : ℤ, (f.isRight → n = 0) ∧
      (M.ofSameSpinTransitions hS).topologicalCharge f (shiftedPotential M g A A1 (complementCutoff S σ1)) = M.topologicalCharge f A + n := by
  have hb := fun p (hp : p ∈ S) => C.exists_int_integral_ball_eq f hp
  choose! nf hnf using hb
  refine ⟨∑ p ∈ S, nf p, fun h => Finset.sum_eq_zero fun p hp => (hnf p hp).1 h, ?_⟩
  have MA := (Fact.out (p := IntegralPropertiesHold)) M.frameGeometry
  have hD' := ((Fact.out (p := HasSmoothOperations)) (M.ofSameSpinTransitions hS) 0 C.rep_isQuaternionicUnitary).isContinuous_topologicalChargeDensity C.isConnection_shiftedPotential f
  have hDc := ((Fact.out (p := HasSmoothOperations)) M 0 C.rep_isQuaternionicUnitary).isContinuous_topologicalChargeDensity C.firstPotential_isConnection f
  have hsub : M.frameGeometry.integral (fun b x => topologicalChargeDensity f (fieldStrength (M.frame b) (shiftedPotential M g A A1 (complementCutoff S σ1) b) x) -
      topologicalChargeDensity f (fieldStrength (M.frame b) (A b) x)) =
      M.frameGeometry.integral (fun b x => topologicalChargeDensity f (fieldStrength (M.frame b) (shiftedPotential M g A A1 (complementCutoff S σ1) b) x)) -
      M.frameGeometry.integral (fun b x => topologicalChargeDensity f (fieldStrength (M.frame b) (A b) x)) := MA.integral_sub hD' hDc
  have hdiff := C.integral_sub_eq_sum_integral_ball f
  simp only [CompatibleMetric.topologicalCharge]
  rw [integral_frameGeometry_ofSameSpinTransitions]
  have hpi : (8 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  have key : M.frameGeometry.integral (fun b x => topologicalChargeDensity f (fieldStrength ((M.ofSameSpinTransitions hS).frame b) (shiftedPotential M g A A1 (complementCutoff S σ1) b) x)) =
      M.frameGeometry.integral (fun b x => topologicalChargeDensity f (fieldStrength (M.frame b) (A b) x)) + 8 * Real.pi ^ 2 * ∑ p ∈ S, nf p := by
    have : M.frameGeometry.integral (fun b x => topologicalChargeDensity f (fieldStrength (M.frame b) (shiftedPotential M g A A1 (complementCutoff S σ1) b) x)) -
        M.frameGeometry.integral (fun b x => topologicalChargeDensity f (fieldStrength (M.frame b) (A b) x)) =
        8 * Real.pi ^ 2 * ∑ p ∈ S, (nf p : ℝ) := by
      rw [← hsub, hdiff, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p hp => (hnf p hp).2
    push_cast
    change M.frameGeometry.integral (fun b x => topologicalChargeDensity f (fieldStrength (M.frame b) (shiftedPotential M g A A1 (complementCutoff S σ1) b) x)) = _
    linarith
  rw [key]
  field_simp

end PotentialExtensionOffFinset
end MonopoleEquations
