import MonopoleEquations.BubblingCompactness.EllipticRegularityStatements
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace InverseFrameBarrier

def inverseFrameAtZero (e : Frame) : RealFourSpace →L[ℝ] RealFourSpace := (e 0).inverse

def inverseFrameSqNorm (e : Frame) (y : RealFourSpace) : ℝ := ⟪inverseFrameAtZero e y, inverseFrameAtZero e y⟫

def fderivInverseFrameSqNorm (e : Frame) : RealFourSpace →L[ℝ] RealFourSpace →L[ℝ] ℝ :=
  (2 : ℝ) • (((ContinuousLinearMap.compL ℝ RealFourSpace RealFourSpace ℝ).flip (inverseFrameAtZero e)).comp ((innerSL ℝ).comp (inverseFrameAtZero e)))

theorem fderivInverseFrameSqNorm_apply (e : Frame) (a b : RealFourSpace) : fderivInverseFrameSqNorm e a b = 2 * ⟪inverseFrameAtZero e a, inverseFrameAtZero e b⟫ := by
  simp [fderivInverseFrameSqNorm]

theorem hasFDerivAt_inverseFrameSqNorm (e : Frame) (y : RealFourSpace) : HasFDerivAt (inverseFrameSqNorm e) (fderivInverseFrameSqNorm e y) y := by
  have h := ((inverseFrameAtZero e).hasFDerivAt (x := y)).inner ℝ ((inverseFrameAtZero e).hasFDerivAt (x := y))
  refine HasFDerivAt.congr_fderiv (f := inverseFrameSqNorm e) h ?_
  ext v
  rw [fderivInverseFrameSqNorm_apply]
  simp [fderivInnerCLM_apply, real_inner_comm]
  ring

theorem fderiv_inverseFrameSqNorm (e : Frame) : fderiv ℝ (inverseFrameSqNorm e) = fderivInverseFrameSqNorm e := funext fun y => (hasFDerivAt_inverseFrameSqNorm e y).fderiv

theorem contDiff_inverseFrameSqNorm (e : Frame) : ContDiff ℝ ∞ (inverseFrameSqNorm e) :=
  (inverseFrameAtZero e).contDiff.inner ℝ (inverseFrameAtZero e).contDiff

theorem inverseFrameSqNorm_zero (e : Frame) : inverseFrameSqNorm e 0 = 0 := by simp [inverseFrameSqNorm]

theorem inverseFrameSqNorm_nonneg (e : Frame) (y : RealFourSpace) : 0 ≤ inverseFrameSqNorm e y := real_inner_self_nonneg

theorem inverseFrameSqNorm_pos {e : Frame} (hT : (e 0).IsInvertible) {y : RealFourSpace} (hy : y ≠ 0) : 0 < inverseFrameSqNorm e y := by
  unfold inverseFrameSqNorm
  rw [real_inner_self_eq_norm_sq]
  have : inverseFrameAtZero e y ≠ 0 := by
    intro h0
    apply hy
    have := hT.self_apply_inverse y
    have h0' : (e 0).inverse y = 0 := h0
    rw [h0', map_zero] at this
    exact this.symm
  positivity

theorem inverseFrameSqNorm_le (e : Frame) (y : RealFourSpace) : inverseFrameSqNorm e y ≤ (‖inverseFrameAtZero e‖ ^ 2 + 1) * ‖y‖ ^ 2 := by
  unfold inverseFrameSqNorm
  rw [real_inner_self_eq_norm_sq]
  have h1 : ‖inverseFrameAtZero e y‖ ≤ ‖inverseFrameAtZero e‖ * ‖y‖ := (inverseFrameAtZero e).le_opNorm y
  have h2 : ‖inverseFrameAtZero e y‖ ^ 2 ≤ (‖inverseFrameAtZero e‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg ‖y‖]

theorem directionalDeriv_inverseFrameSqNorm (e : Frame) (i : Fin 4) (y : RealFourSpace) :
    e.directionalDeriv i (inverseFrameSqNorm e) y = 2 * ⟪inverseFrameAtZero e y, inverseFrameAtZero e (e.basisVector i y)⟫ := by
  simp [Frame.directionalDeriv, fderiv_inverseFrameSqNorm, fderivInverseFrameSqNorm_apply]

theorem frameSumSecondDeriv_inverseFrameSqNorm (hL : FrameSumSecondDerivRules) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {y : RealFourSpace} (hy : y ∈ U) :
    frameSumSecondDeriv e (inverseFrameSqNorm e) y = ∑ i, (2 * ⟪inverseFrameAtZero e (e.basisVector i y), inverseFrameAtZero e (e.basisVector i y)⟫ +
      2 * ⟪inverseFrameAtZero e y, inverseFrameAtZero e (fderiv ℝ (e.basisVector i) y (e.basisVector i y))⟫) := by
  rw [(hL e U he).2.2.2 (inverseFrameSqNorm e) (contDiff_inverseFrameSqNorm e).contDiffOn y hy]
  simp [fderiv_inverseFrameSqNorm, fderivInverseFrameSqNorm_apply]

theorem contDiffAt_basisVector_zero {e : Frame} {R : ℝ} (he : e.IsSmoothOn (ball 0 R)) (hR : 0 < R) (i : Fin 4) :
    ContDiffAt ℝ ∞ (e.basisVector i) 0 := by
  have h0 : ContDiffAt ℝ ∞ e 0 := he.contDiffOn.contDiffAt (he.isOpen.mem_nhds (mem_ball_self hR))
  exact h0.clm_apply contDiffAt_const

theorem inverseFrameAtZero_basisVector_zero {e : Frame} (hT : (e 0).IsInvertible) (i : Fin 4) :
    inverseFrameAtZero e (e.basisVector i 0) = EuclideanSpace.single i 1 := hT.inverse_apply_self _

theorem tendsto_frameSumSecondDeriv_inverseFrameSqNorm (hL : FrameSumSecondDerivRules) {e : Frame} {R : ℝ} (he : e.IsSmoothOn (ball 0 R)) (hR : 0 < R) :
    Tendsto (frameSumSecondDeriv e (inverseFrameSqNorm e)) (𝓝[≠] 0) (𝓝 8) := by
  set F : RealFourSpace → ℝ := fun y => ∑ i, (2 * ⟪inverseFrameAtZero e (e.basisVector i y), inverseFrameAtZero e (e.basisVector i y)⟫ +
      2 * ⟪inverseFrameAtZero e y, inverseFrameAtZero e (fderiv ℝ (e.basisVector i) y (e.basisVector i y))⟫) with hFdef
  have hT := he.isInvertible 0 (mem_ball_self hR)
  have hv : ∀ i, ContinuousAt (e.basisVector i) 0 := fun i => (contDiffAt_basisVector_zero he hR i).continuousAt
  have hd : ∀ i, ContinuousAt (fderiv ℝ (e.basisVector i)) 0 := fun i =>
    ((contDiffAt_basisVector_zero he hR i).fderiv_right (m := 0) (by simp)).continuousAt
  have hc : ContinuousAt F 0 := by
    have hvi : ∀ i, ContinuousAt (fun y => inverseFrameAtZero e (e.basisVector i y)) 0 := fun i =>
      (inverseFrameAtZero e).continuous.continuousAt.comp (hv i)
    have hdi : ∀ i, ContinuousAt (fun y => inverseFrameAtZero e (fderiv ℝ (e.basisVector i) y (e.basisVector i y))) 0 := fun i =>
      (inverseFrameAtZero e).continuous.continuousAt.comp ((hd i).clm_apply (hv i))
    refine tendsto_finsetSum _ (fun i _ => ?_)
    exact (continuousAt_const.mul ((hvi i).inner (hvi i))).add
      (continuousAt_const.mul ((inverseFrameAtZero e).continuous.continuousAt.inner (hdi i)))
  have hF0 : F 0 = 8 := by
    simp only [hFdef, inverseFrameAtZero_basisVector_zero hT, map_zero, inner_zero_left, add_zero]
    simp [Fin.sum_univ_four]
    norm_num
  have heq : F =ᶠ[𝓝[≠] 0] frameSumSecondDeriv e (inverseFrameSqNorm e) := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : RealFourSpace) hR)] with y hy
    exact (frameSumSecondDeriv_inverseFrameSqNorm hL he hy).symm
  have ht := hc.tendsto
  rw [hF0] at ht
  exact (ht.mono_left nhdsWithin_le_nhds).congr' heq

theorem sum_inner_sq_sub (w : RealFourSpace) (f : Fin 4 → RealFourSpace) :
    |∑ i, ⟪w, f i⟫ ^ 2 - ⟪w, w⟫| ≤
      ⟪w, w⟫ * ∑ i, ‖f i - EuclideanSpace.single i 1‖ * ‖f i + EuclideanSpace.single i 1‖ := by
  have hw : ⟪w, w⟫ = ∑ i, ⟪w, EuclideanSpace.single i (1 : ℝ)⟫ ^ 2 := by
    rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_inner_mul_inner w w]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [EuclideanSpace.basisFun_apply, real_inner_comm (EuclideanSpace.single i 1) w, sq]
  rw [hw, ← Finset.sum_sub_distrib, Finset.mul_sum, ← hw]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  have h1 : ⟪w, f i⟫ ^ 2 - ⟪w, EuclideanSpace.single i (1 : ℝ)⟫ ^ 2 =
      ⟪w, f i - EuclideanSpace.single i 1⟫ * ⟪w, f i + EuclideanSpace.single i 1⟫ := by
    rw [inner_sub_right, inner_add_right]; ring
  rw [h1, abs_mul, real_inner_self_eq_norm_sq]
  have a1 := abs_real_inner_le_norm w (f i - EuclideanSpace.single i 1)
  have a2 := abs_real_inner_le_norm w (f i + EuclideanSpace.single i 1)
  calc |⟪w, f i - EuclideanSpace.single i 1⟫| * |⟪w, f i + EuclideanSpace.single i 1⟫|
      ≤ (‖w‖ * ‖f i - EuclideanSpace.single i 1‖) * (‖w‖ * ‖f i + EuclideanSpace.single i 1‖) :=
        mul_le_mul a1 a2 (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem tendsto_frameGradientSq_div_inverseFrameSqNorm {e : Frame} {R : ℝ} (he : e.IsSmoothOn (ball 0 R)) (hR : 0 < R) :
    Tendsto (fun y => frameGradientSq e (inverseFrameSqNorm e) y / inverseFrameSqNorm e y) (𝓝[≠] 0) (𝓝 4) := by
  have hT := he.isInvertible 0 (mem_ball_self hR)
  set h : RealFourSpace → ℝ := fun y => ∑ i, ‖inverseFrameAtZero e (e.basisVector i y) - EuclideanSpace.single i 1‖ *
      ‖inverseFrameAtZero e (e.basisVector i y) + EuclideanSpace.single i 1‖ with hhdef
  have hv : ∀ i, ContinuousAt (fun y => inverseFrameAtZero e (e.basisVector i y)) 0 := fun i =>
    (inverseFrameAtZero e).continuous.continuousAt.comp (contDiffAt_basisVector_zero he hR i).continuousAt
  have hc : ContinuousAt h 0 := by
    refine tendsto_finsetSum _ (fun i _ => ?_)
    exact (((hv i).sub continuousAt_const).norm).mul (((hv i).add continuousAt_const).norm)
  have h0 : h 0 = 0 := by simp [hhdef, inverseFrameAtZero_basisVector_zero hT]
  have ht := hc.tendsto
  rw [h0] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using (ht.mono_left nhdsWithin_le_nhds).const_mul 4)
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hq := inverseFrameSqNorm_pos hT hy
  have hg : frameGradientSq e (inverseFrameSqNorm e) y = 4 * ∑ i, ⟪inverseFrameAtZero e y, inverseFrameAtZero e (e.basisVector i y)⟫ ^ 2 := by
    simp only [frameGradientSq, directionalDeriv_inverseFrameSqNorm, mul_pow, Finset.mul_sum]; norm_num
  have key := sum_inner_sq_sub (inverseFrameAtZero e y) (fun i => inverseFrameAtZero e (e.basisVector i y))
  have hqe : inverseFrameSqNorm e y = ⟪inverseFrameAtZero e y, inverseFrameAtZero e y⟫ := rfl
  rw [← hqe] at key
  rw [hg, Real.norm_eq_abs]
  have : 4 * (∑ i, ⟪inverseFrameAtZero e y, inverseFrameAtZero e (e.basisVector i y)⟫ ^ 2) / inverseFrameSqNorm e y - 4 =
      4 * ((∑ i, ⟪inverseFrameAtZero e y, inverseFrameAtZero e (e.basisVector i y)⟫ ^ 2 - inverseFrameSqNorm e y) / inverseFrameSqNorm e y) := by
    field_simp
  rw [this, abs_mul, abs_div, abs_of_pos hq, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  gcongr
  rw [div_le_iff₀ hq]
  linarith [key]

end InverseFrameBarrier
end MonopoleEquations
