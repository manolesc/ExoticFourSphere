import MonopoleEquations.BubblingCompactness.SubsolutionBarrierBound
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

open InverseFrameBarrier in
theorem removablePointSingularity [Fact FrameSumSecondDerivRules] : SubsolutionBoundedNearPuncture := by
  intro e u R K δ hR hδ0 hδ1 he hu hyp
  have hL : FrameSumSecondDerivRules := Fact.out
  have hT := he.isInvertible 0 (mem_ball_self hR)
  set b : ℝ := ‖inverseFrameAtZero e‖ ^ 2 + 1 with hbdef
  have hb : 0 < b := by positivity
  set K0 : ℝ := max K 1 with hK0def
  have hK0 : 0 < K0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set K' : ℝ := K0 * b ^ (1 - δ / 2) with hK'def
  have hK' : 0 < K' := mul_pos hK0 (Real.rpow_pos_of_pos hb _)
  have hW : ∀ y ∈ ball (0 : RealFourSpace) R \ {0}, K * ‖y‖ ^ (δ - 2) ≤ K' * inverseFrameSqNorm e y ^ (δ / 2 - 1) := by
    intro y hy
    have hy0 : y ≠ 0 := by simpa using hy.2
    have hq := inverseFrameSqNorm_pos hT hy0
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hqle := inverseFrameSqNorm_le e y
    have h1 : ‖y‖ ^ (δ - 2) = (‖y‖ ^ 2) ^ (δ / 2 - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le]; norm_num; ring_nf
    have h2 : (‖y‖ ^ 2) ^ (δ / 2 - 1) ≤ (inverseFrameSqNorm e y / b) ^ (δ / 2 - 1) :=
      Real.rpow_le_rpow_of_nonpos (div_pos hq hb)
        (by rw [div_le_iff₀ hb]; linarith [mul_comm b (‖y‖ ^ 2)]) (by linarith)
    have h3 : (inverseFrameSqNorm e y / b) ^ (δ / 2 - 1) = inverseFrameSqNorm e y ^ (δ / 2 - 1) * b ^ (1 - δ / 2) := by
      rw [Real.div_rpow hq.le hb.le, show 1 - δ / 2 = -(δ / 2 - 1) by ring, Real.rpow_neg hb.le,
        div_eq_mul_inv]
    have h4 : K * ‖y‖ ^ (δ - 2) ≤ K0 * ‖y‖ ^ (δ - 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn.le _)
    calc K * ‖y‖ ^ (δ - 2) ≤ K0 * ‖y‖ ^ (δ - 2) := h4
      _ ≤ K0 * (inverseFrameSqNorm e y ^ (δ / 2 - 1) * b ^ (1 - δ / 2)) := by
        rw [h1, ← h3]; exact mul_le_mul_of_nonneg_left h2 hK0.le
      _ = K' * inverseFrameSqNorm e y ^ (δ / 2 - 1) := by rw [hK'def]; ring
  obtain ⟨K1, hK1, hev⟩ := exists_frameSumSecondDeriv_barrier_lt hL he hR hδ0 hδ1 hK'
  obtain ⟨ρ0, hρ0, hρ0P⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  have hV : ∀ y ∈ ball (0 : RealFourSpace) ρ0 \ {0}, y ∈ ball (0 : RealFourSpace) R ∧ K1 * inverseFrameSqNorm e y ^ (δ / 2) ≤ 1 ∧
      ∀ η : ℝ, 0 ≤ η → frameSumSecondDeriv e (barrier e K1 δ η) y <
        -(K' * inverseFrameSqNorm e y ^ (δ / 2 - 1)) * barrier e K1 δ η y :=
    fun y hy => hρ0P (mem_ball.mp hy.1) hy.2
  have heU : e.IsSmoothOn (ball 0 ρ0 \ {0}) :=
    ⟨isOpen_ball.sdiff isClosed_singleton, he.contDiffOn.mono (fun y hy => (hV y hy).1),
      fun y hy => he.isInvertible y (hV y hy).1⟩
  have hVR : ∀ y ∈ ball (0 : RealFourSpace) ρ0 \ {0}, y ∈ ball (0 : RealFourSpace) R \ {0} :=
    fun y hy => ⟨(hV y hy).1, hy.2⟩
  have hu' : ContDiffOn ℝ ∞ u (ball 0 ρ0 \ {0}) := hu.mono hVR
  have hsub : ∀ y ∈ ball (0 : RealFourSpace) ρ0 \ {0}, 0 ≤ u y ∧ u y ≤ K' * inverseFrameSqNorm e y ^ (δ / 2 - 1) ∧
      -(K' * inverseFrameSqNorm e y ^ (δ / 2 - 1) * u y) ≤ frameSumSecondDeriv e u y := by
    intro y hy
    obtain ⟨h0, h1, h2⟩ := hyp y (hVR y hy)
    have hWy := hW y (hVR y hy)
    have h3 := mul_le_mul_of_nonneg_right hWy h0
    exact ⟨h0, h1.trans hWy, by linarith⟩
  set ρ := ρ0 / 2 with hρdef
  have hρ : 0 < ρ := by positivity
  have hsph : sphere (0 : RealFourSpace) ρ ⊆ ball 0 ρ0 \ {0} := by
    intro y hy
    rw [mem_sphere] at hy
    refine ⟨mem_ball.mpr (by rw [hy]; linarith), ?_⟩
    intro h0
    rw [mem_singleton_iff] at h0
    rw [h0, dist_self] at hy
    linarith
  obtain ⟨M1, hM1⟩ := (isCompact_sphere (0 : RealFourSpace) ρ).bddAbove_image (hu'.continuousOn.mono hsph)
  set M0 := max M1 0 with hM0def
  have hM0 : 0 ≤ M0 := le_max_right _ _
  have hM : ∀ y ∈ sphere (0 : RealFourSpace) ρ, u y ≤ M0 := fun y hy =>
    le_max_of_le_left (hM1 (mem_image_of_mem u hy))
  refine ⟨ρ, 2 * M0, hρ, fun y hy => ?_⟩
  have hyc : y ∈ closedBall (0 : RealFourSpace) ρ \ {0} := ⟨ball_subset_closedBall hy.1, hy.2⟩
  have hcmp : ∀ η : ℝ, 0 < η → u y ≤ M0 * barrier e K1 δ η y := fun η hη =>
    le_mul_barrier_of_subsolution hL hρ hδ0 (by linarith) hT hη hK' heU hu'
      (fun z hz => ⟨(hV z hz).2.1, (hV z hz).2.2 η hη.le⟩) hsub hM0 hM y hyc
  have hcont : Continuous (fun η : ℝ => M0 * barrier e K1 δ η y) := by
    unfold barrier; fun_prop
  have ht : Tendsto (fun η : ℝ => M0 * barrier e K1 δ η y) (𝓝[>] 0) (𝓝 (M0 * barrier e K1 δ 0 y)) :=
    (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle := ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun η hη => hcmp η hη)
  have hψ0 : barrier e K1 δ 0 y ≤ 2 := by
    have : 0 ≤ K1 * inverseFrameSqNorm e y ^ (δ / 2) := mul_nonneg hK1.le (Real.rpow_nonneg (inverseFrameSqNorm_nonneg e y) _)
    unfold barrier; linarith
  calc u y ≤ M0 * barrier e K1 δ 0 y := hle
    _ ≤ M0 * 2 := mul_le_mul_of_nonneg_left hψ0 hM0
    _ = 2 * M0 := by ring

instance instFactRemovablePointSingularity [Fact FrameSumSecondDerivRules] : Fact SubsolutionBoundedNearPuncture := ⟨removablePointSingularity⟩

end MonopoleEquations
