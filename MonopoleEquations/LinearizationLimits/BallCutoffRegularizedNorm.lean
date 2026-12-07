import MonopoleEquations.LinearizationLimits.BallPowFourDerivativeBounds
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BallIntegralPowFourBound

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

structure BallCutoff (R : ℝ) where
  bump : ContDiffBump (0 : RealFourSpace)
  rIn_eq : bump.rIn = R
  rOut_eq : bump.rOut = 3 * R / 2
  derivBound : ℝ
  norm_fderiv_le : ∀ y, ‖fderiv ℝ bump y‖ ≤ derivBound

theorem nonempty_ballCutoff {R : ℝ} (hR : 0 < R) : Nonempty (BallCutoff R) := by
  let b : ContDiffBump (0 : RealFourSpace) := ⟨R, 3 * R / 2, hR, by linarith⟩
  obtain ⟨C, hC⟩ := ((b.contDiff (n := 1)).continuous_fderiv (by simp)).bounded_above_of_compact_support
    (b.hasCompactSupport.fderiv ℝ)
  exact ⟨⟨b, rfl, rfl, C, hC⟩⟩

variable {R : ℝ}

def cutoffAt (c : BallCutoff R) (z y : RealFourSpace) : ℝ := c.bump (y - z)

theorem cutoffAt_spec (c : BallCutoff R) (z : RealFourSpace) :
    ContDiff ℝ ∞ (cutoffAt c z) ∧ (∀ y, 0 ≤ cutoffAt c z y ∧ cutoffAt c z y ≤ 1) ∧ (∀ y ∈ ball z R, cutoffAt c z y = 1) ∧
    (∀ y, 3 * R / 2 ≤ dist y z → cutoffAt c z y = 0) ∧
    ∀ y, HasFDerivAt (cutoffAt c z) (fderiv ℝ c.bump (y - z)) y := by
  refine ⟨c.bump.contDiff.comp (contDiff_id.sub contDiff_const), fun y => ⟨c.bump.nonneg, c.bump.le_one⟩,
    fun y hy => ?_, fun y hy => ?_, fun y => ?_⟩
  · apply c.bump.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right, ← dist_eq_norm, c.rIn_eq]; exact (mem_ball.1 hy).le
  · apply c.bump.zero_of_le_dist
    rw [dist_zero_right, ← dist_eq_norm, c.rOut_eq]; exact hy
  · have hsub : HasFDerivAt (fun x : RealFourSpace => x - z) (ContinuousLinearMap.id ℝ RealFourSpace) y :=
      (hasFDerivAt_id y).sub_const z
    have h := HasFDerivAt.comp y
      ((c.bump.contDiff (n := 1)).differentiable (by simp) (y - z)).hasFDerivAt hsub
    rw [ContinuousLinearMap.comp_id] at h
    exact h

def cutoffRegularizedNorm (c : BallCutoff R) (z : RealFourSpace) (u : RealFourSpace → W) (δ : ℝ) (y : RealFourSpace) : ℝ := cutoffAt c z y * √(‖u y‖ ^ 2 + δ ^ 2)

theorem cutoffRegularizedNorm_eventuallyEq_zero (c : BallCutoff R) (z : RealFourSpace) (u : RealFourSpace → W) (δ : ℝ) {y : RealFourSpace} (hy : 3 * R / 2 < dist y z) :
    cutoffRegularizedNorm c z u δ =ᶠ[𝓝 y] fun _ => 0 := by
  have ho : IsOpen {x : RealFourSpace | 3 * R / 2 < dist x z} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  filter_upwards [ho.mem_nhds hy] with x hx
  simp [cutoffRegularizedNorm, (cutoffAt_spec c z).2.2.2.1 x (le_of_lt hx)]

theorem contDiff_cutoffRegularizedNorm (c : BallCutoff R) (hR : 0 < R) {z : RealFourSpace} {u : RealFourSpace → W}
    (hu : ContDiffOn ℝ ∞ u (ball z (3 * R))) {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 1 (cutoffRegularizedNorm c z u δ) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ ball z (3 * R)
  · have hu1 : ContDiffAt ℝ 1 u y := (hu.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by simp)
    show ContDiffAt ℝ 1 (fun y => cutoffAt c z y * √(‖u y‖ ^ 2 + δ ^ 2)) y
    exact ((cutoffAt_spec c z).1.contDiffAt.of_le (by simp)).mul
      (((hu1.norm_sq ℝ).add contDiffAt_const).sqrt (by positivity : ‖u y‖ ^ 2 + δ ^ 2 ≠ 0))
  · have : 3 * R / 2 < dist y z := by rw [mem_ball, not_lt] at hy; linarith
    exact contDiffAt_const.congr_of_eventuallyEq (cutoffRegularizedNorm_eventuallyEq_zero c z u δ this)

theorem hasCompactSupport_cutoffRegularizedNorm (c : BallCutoff R) (z : RealFourSpace) (u : RealFourSpace → W) (δ : ℝ) : HasCompactSupport (cutoffRegularizedNorm c z u δ) :=
  HasCompactSupport.intro (isCompact_closedBall z (3 * R / 2)) fun y hy => by
    rw [mem_closedBall, not_le] at hy; simp [cutoffRegularizedNorm, (cutoffAt_spec c z).2.2.2.1 y hy.le]

theorem sq_norm_fderiv_cutoffRegularizedNorm_le (hSC : ScalarIdentities) (c : BallCutoff R) (hR : 0 < R) {e : Frame} {Γ : Connection W}
    {u : RealFourSpace → W} {z : RealFourSpace} {K : ℝ} (he : e.IsSmoothOn (ball z (3 * R)))
    (hK : FrameBoundedOn e (ball z (3 * R)) 0 K) (hΓ : Γ.IsMetricOn (ball z (3 * R)))
    (hu : ContDiffOn ℝ ∞ u (ball z (3 * R))) {δ : ℝ} (hδ : 0 < δ) (y : RealFourSpace) :
    ‖fderiv ℝ (cutoffRegularizedNorm c z u δ) y‖ ^ 2 ≤ (ball z (2 * R)).indicator (fun x =>
      2 * (K ^ 2 + c.derivBound ^ 2) * (‖u x‖ ^ 2 + ‖covariantDeriv e Γ u x‖ ^ 2) + 2 * c.derivBound ^ 2 * δ ^ 2) y := by
  by_cases hy : y ∈ ball z (2 * R)
  · rw [indicator_of_mem hy]
    have hy3 : y ∈ ball z (3 * R) := ball_subset_ball (by linarith) hy
    have hud : DifferentiableAt ℝ u y :=
      (hu.differentiableOn (by simp)).differentiableAt (isOpen_ball.mem_nhds hy3)
    obtain ⟨D, hD, hDn⟩ := exists_hasFDerivAt_sqrt_normSq_add_sq hSC hΓ hy3 hud (he.isInvertible y hy3) (hK y hy3).1 hδ
    have hχ := cutoffAt_spec c z
    have hFd : HasFDerivAt (fun y => cutoffAt c z y * √(‖u y‖ ^ 2 + δ ^ 2))
        (cutoffAt c z y • D + √(‖u y‖ ^ 2 + δ ^ 2) • fderiv ℝ c.bump (y - z)) y := (hχ.2.2.2.2 y).mul hD
    rw [show cutoffRegularizedNorm c z u δ = fun y => cutoffAt c z y * √(‖u y‖ ^ 2 + δ ^ 2) from rfl, hFd.fderiv]
    set s := √(‖u y‖ ^ 2 + δ ^ 2)
    have hs2 : s ^ 2 = ‖u y‖ ^ 2 + δ ^ 2 := Real.sq_sqrt (by positivity)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have h1 : ‖cutoffAt c z y • D + s • fderiv ℝ c.bump (y - z)‖ ≤ K * ‖covariantDeriv e Γ u y‖ + c.derivBound * s := by
      calc _ ≤ ‖cutoffAt c z y • D‖ + ‖s • fderiv ℝ c.bump (y - z)‖ := norm_add_le _ _
        _ = |cutoffAt c z y| * ‖D‖ + s * ‖fderiv ℝ c.bump (y - z)‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs0]
        _ ≤ 1 * (K * ‖covariantDeriv e Γ u y‖) + s * c.derivBound := by
            gcongr
            · rw [abs_of_nonneg (hχ.2.1 y).1]; exact (hχ.2.1 y).2
            · exact c.norm_fderiv_le _
        _ = _ := by ring
    calc _ ≤ (K * ‖covariantDeriv e Γ u y‖ + c.derivBound * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ 2 * (K * ‖covariantDeriv e Γ u y‖) ^ 2 + 2 * (c.derivBound * s) ^ 2 := by
          nlinarith [sq_nonneg (K * ‖covariantDeriv e Γ u y‖ - c.derivBound * s)]
      _ = 2 * K ^ 2 * ‖covariantDeriv e Γ u y‖ ^ 2 + 2 * c.derivBound ^ 2 * ‖u y‖ ^ 2 + 2 * c.derivBound ^ 2 * δ ^ 2 := by
          rw [mul_pow, mul_pow, hs2]; ring
      _ ≤ _ := by
          nlinarith [mul_nonneg (sq_nonneg K) (sq_nonneg ‖u y‖),
            mul_nonneg (sq_nonneg c.derivBound) (sq_nonneg ‖covariantDeriv e Γ u y‖)]
  · rw [indicator_of_notMem hy]
    have : 3 * R / 2 < dist y z := by rw [mem_ball, not_lt] at hy; linarith
    rw [(cutoffRegularizedNorm_eventuallyEq_zero c z u δ this).fderiv_eq]; simp

end BallIntegralPowFourBound
end MonopoleEquations
