import MonopoleEquations.BubblingCompactness.InverseFrameSqNorm
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace InverseFrameBarrier

theorem directionalDeriv_const (e : Frame) (i : Fin 4) (c : ℝ) : e.directionalDeriv i (fun _ : RealFourSpace => c) = fun _ => 0 := by
  funext x; simp [Frame.directionalDeriv]

theorem frameSumSecondDeriv_const (e : Frame) (c : ℝ) (x : RealFourSpace) : frameSumSecondDeriv e (fun _ => c) x = 0 := by
  simp [frameSumSecondDeriv, directionalDeriv_const]

theorem frameSumSecondDeriv_add (hL : FrameSumSecondDerivRules) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {u v : RealFourSpace → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) {x : RealFourSpace} (hx : x ∈ U) :
    frameSumSecondDeriv e (fun y => u y + v y) x = frameSumSecondDeriv e u x + frameSumSecondDeriv e v x :=
  ((hL e U he).2.1 u v hu hv x hx).2

theorem frameSumSecondDeriv_const_mul (hL : FrameSumSecondDerivRules) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {u : RealFourSpace → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (c : ℝ) {x : RealFourSpace} (hx : x ∈ U) :
    frameSumSecondDeriv e (fun y => c * u y) x = c * frameSumSecondDeriv e u x := by
  have h := ((hL e U he).2.1 (fun _ => c) u contDiffOn_const hu x hx).1
  rw [h, frameSumSecondDeriv_const]
  simp [directionalDeriv_const]

theorem contDiffOn_rpow_const_Ioi (p : ℝ) : ContDiffOn ℝ ∞ (fun t : ℝ => t ^ p) (Ioi 0) :=
  fun _ ht => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt ht)).contDiffWithinAt

theorem contDiffOn_inverseFrameSqNorm_rpow (e : Frame) {U : Set RealFourSpace} (hU : ∀ y ∈ U, 0 < inverseFrameSqNorm e y) (p : ℝ) :
    ContDiffOn ℝ ∞ (fun y => inverseFrameSqNorm e y ^ p) U :=
  (contDiffOn_rpow_const_Ioi p).comp (contDiff_inverseFrameSqNorm e).contDiffOn (fun y hy => hU y hy)

theorem deriv_deriv_rpow_const (p t : ℝ) (ht : 0 < t) :
    deriv (deriv fun s : ℝ => s ^ p) t = p * ((p - 1) * t ^ (p - 2)) := by
  rw [Real.deriv_rpow_const', deriv_const_mul_field']
  show p * deriv (fun x : ℝ => x ^ (p - 1)) t = _
  rw [Real.deriv_rpow_const, show p - 1 - 1 = p - 2 by ring]

theorem frameSumSecondDeriv_inverseFrameSqNorm_rpow (hL : FrameSumSecondDerivRules) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U)
    (hU : ∀ y ∈ U, 0 < inverseFrameSqNorm e y) (p : ℝ) {x : RealFourSpace} (hx : x ∈ U) :
    frameSumSecondDeriv e (fun y => inverseFrameSqNorm e y ^ p) x = inverseFrameSqNorm e x ^ (p - 1) *
      (p * frameSumSecondDeriv e (inverseFrameSqNorm e) x + p * (p - 1) * (frameGradientSq e (inverseFrameSqNorm e) x / inverseFrameSqNorm e x)) := by
  have hq := hU x hx
  have h := ((hL e U he).2.2.1 (inverseFrameSqNorm e) (fun t => t ^ p) (Ioi 0) isOpen_Ioi (contDiffOn_rpow_const_Ioi p)
    (contDiff_inverseFrameSqNorm e).contDiffOn (fun y hy => hU y hy) x hx).1
  have h2 : inverseFrameSqNorm e x ^ (p - 2) = inverseFrameSqNorm e x ^ (p - 1) / inverseFrameSqNorm e x := by
    rw [← Real.rpow_sub_one hq.ne']; ring_nf
  rw [h, Real.deriv_rpow_const, deriv_deriv_rpow_const p _ hq, h2]
  field_simp

theorem tendsto_inverseFrameSqNorm_rpow_zero (e : Frame) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun y => inverseFrameSqNorm e y ^ p) (𝓝 0) (𝓝 0) := by
  have h1 : Tendsto (inverseFrameSqNorm e) (𝓝 0) (𝓝 0) := by
    have := (contDiff_inverseFrameSqNorm e).continuous.tendsto 0
    rwa [inverseFrameSqNorm_zero] at this
  have h2 := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
  rw [Real.zero_rpow hp.ne'] at h2
  exact h2.comp h1

def barrier (e : Frame) (K1 δ η : ℝ) (y : RealFourSpace) : ℝ :=
  2 + (-K1) * inverseFrameSqNorm e y ^ (δ / 2) + η * inverseFrameSqNorm e y ^ (-1 + δ / 4)

theorem exists_frameSumSecondDeriv_barrier_lt (hL : FrameSumSecondDerivRules) {e : Frame} {R : ℝ} (he : e.IsSmoothOn (ball 0 R)) (hR : 0 < R)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) {K' : ℝ} (hK' : 0 < K') :
    ∃ K1 : ℝ, 0 < K1 ∧ ∀ᶠ y in 𝓝[≠] (0 : RealFourSpace), y ∈ ball (0 : RealFourSpace) R ∧ K1 * inverseFrameSqNorm e y ^ (δ / 2) ≤ 1 ∧
      ∀ η : ℝ, 0 ≤ η → frameSumSecondDeriv e (barrier e K1 δ η) y < -(K' * inverseFrameSqNorm e y ^ (δ / 2 - 1)) * barrier e K1 δ η y := by
  have hT := he.isInvertible 0 (mem_ball_self hR)
  set c0 : ℝ := 4 * (δ / 2) * (δ / 2 + 1) with hc0def
  set c1 : ℝ := 4 * (-1 + δ / 4) * (-1 + δ / 4 + 1) with hc1def
  have hc0 : 0 < c0 := by positivity
  have hc1 : c1 < 0 := by
    have h1 : -1 + δ / 4 < 0 := by linarith
    have h2 : 0 < -1 + δ / 4 + 1 := by linarith
    have := mul_neg_of_neg_of_pos h1 h2
    rw [hc1def]; linarith
  set K1 : ℝ := 8 * K' / c0 with hK1def
  have hK1 : 0 < K1 := by positivity
  have hK1c : K1 * c0 = 8 * K' := by rw [hK1def]; field_simp
  refine ⟨K1, hK1, ?_⟩
  have hA := tendsto_frameSumSecondDeriv_inverseFrameSqNorm hL he hR
  have hB := tendsto_frameGradientSq_div_inverseFrameSqNorm he hR
  have hS0 := (hA.const_mul (δ / 2)).add (hB.const_mul ((δ / 2) * (δ / 2 - 1)))
  have hS1 := (hA.const_mul (-1 + δ / 4)).add (hB.const_mul ((-1 + δ / 4) * (-1 + δ / 4 - 1)))
  have E2 := hS0.eventually (lt_mem_nhds (show c0 / 2 < δ / 2 * 8 + δ / 2 * (δ / 2 - 1) * 4 by
    rw [hc0def]; nlinarith))
  have E3 := hS1.eventually (gt_mem_nhds (show
    (-1 + δ / 4) * 8 + (-1 + δ / 4) * (-1 + δ / 4 - 1) * 4 < c1 / 2 by rw [hc1def] at hc1 ⊢; nlinarith))
  have hp0 : 0 < δ / 2 := by positivity
  have hev_inv := ((tendsto_inverseFrameSqNorm_rpow_zero e hp0).eventually (gt_mem_nhds (show (0:ℝ) < 1 / K1 by positivity))).filter_mono
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set RealFourSpace)))
  have E5 := ((tendsto_inverseFrameSqNorm_rpow_zero e hp0).eventually (gt_mem_nhds
    (show (0:ℝ) < -c1 / 2 / K' by have : 0 < -c1 / 2 := by linarith
                                  positivity))).filter_mono
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set RealFourSpace)))
  have E1 : ∀ᶠ y in 𝓝[≠] (0 : RealFourSpace), y ∈ ball (0 : RealFourSpace) R :=
    nhdsWithin_le_nhds (ball_mem_nhds (0 : RealFourSpace) hR)
  set U : Set RealFourSpace := ball 0 R \ {0} with hUdef
  have hUo : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have heU : e.IsSmoothOn U := ⟨hUo, he.contDiffOn.mono sdiff_subset, fun x hx => he.isInvertible x hx.1⟩
  have hUq : ∀ y ∈ U, 0 < inverseFrameSqNorm e y := fun y hy => inverseFrameSqNorm_pos hT (by simpa using hy.2)
  filter_upwards [self_mem_nhdsWithin, E1, E2, E3, hev_inv, E5] with y h0 h1 h2 h3 h4 h5
  have hyU : y ∈ U := ⟨h1, h0⟩
  have hq := hUq y hyU
  refine ⟨h1, ?_, fun η hη => ?_⟩
  · rw [lt_div_iff₀ hK1] at h4; linarith
  have c0' := contDiffOn_inverseFrameSqNorm_rpow e hUq (δ / 2)
  have c1' := contDiffOn_inverseFrameSqNorm_rpow e hUq (-1 + δ / 4)
  have e1 := frameSumSecondDeriv_add hL heU (u := fun z => 2 + (-K1) * inverseFrameSqNorm e z ^ (δ / 2))
    (v := fun z => η * inverseFrameSqNorm e z ^ (-1 + δ / 4)) (contDiffOn_const.add (contDiffOn_const.mul c0'))
    (contDiffOn_const.mul c1') hyU
  have e2 := frameSumSecondDeriv_add hL heU (u := fun _ => 2) (v := fun z => (-K1) * inverseFrameSqNorm e z ^ (δ / 2))
    contDiffOn_const (contDiffOn_const.mul c0') hyU
  have e3 := frameSumSecondDeriv_const_mul hL heU c0' (-K1) hyU
  have e4 := frameSumSecondDeriv_const_mul hL heU c1' η hyU
  have e5 := frameSumSecondDeriv_inverseFrameSqNorm_rpow hL heU hUq (δ / 2) hyU
  have e6 := frameSumSecondDeriv_inverseFrameSqNorm_rpow hL heU hUq (-1 + δ / 4) hyU
  have hpsi : barrier e K1 δ η = fun z => (2 + (-K1) * inverseFrameSqNorm e z ^ (δ / 2)) + η * inverseFrameSqNorm e z ^ (-1 + δ / 4) := rfl
  rw [hpsi, e1, e2, frameSumSecondDeriv_const, e3, e4, e5, e6]
  simp only [barrier]
  have hP0 : inverseFrameSqNorm e y ^ (δ / 2) = inverseFrameSqNorm e y ^ (δ / 2 - 1) * inverseFrameSqNorm e y := by
    rw [Real.rpow_sub_one hq.ne']; field_simp
  have hP1 : inverseFrameSqNorm e y ^ (-1 + δ / 4) = inverseFrameSqNorm e y ^ (-1 + δ / 4 - 1) * inverseFrameSqNorm e y := by
    rw [Real.rpow_sub_one hq.ne']; field_simp
  rw [hP1]
  rw [lt_div_iff₀ hK'] at h5
  rw [hP0] at h5
  have hX0 : 0 < inverseFrameSqNorm e y ^ (δ / 2 - 1) := Real.rpow_pos_of_pos hq _
  have hX1 : 0 < inverseFrameSqNorm e y ^ (-1 + δ / 4 - 1) := Real.rpow_pos_of_pos hq _
  have hP0n : 0 ≤ inverseFrameSqNorm e y ^ (δ / 2) := (Real.rpow_pos_of_pos hq _).le
  set X0 := inverseFrameSqNorm e y ^ (δ / 2 - 1)
  set X1 := inverseFrameSqNorm e y ^ (-1 + δ / 4 - 1)
  set P0 := inverseFrameSqNorm e y ^ (δ / 2)
  set S0 := δ / 2 * frameSumSecondDeriv e (inverseFrameSqNorm e) y + δ / 2 * (δ / 2 - 1) * (frameGradientSq e (inverseFrameSqNorm e) y / inverseFrameSqNorm e y)
  set S1 := (-1 + δ / 4) * frameSumSecondDeriv e (inverseFrameSqNorm e) y +
    (-1 + δ / 4) * (-1 + δ / 4 - 1) * (frameGradientSq e (inverseFrameSqNorm e) y / inverseFrameSqNorm e y)
  have i1 : K1 * X0 * (c0 / 2) < K1 * X0 * S0 := mul_lt_mul_of_pos_left h2 (by positivity)
  have i1' : K1 * X0 * (c0 / 2) = 4 * K' * X0 := by
    rw [show K1 * X0 * (c0 / 2) = X0 * (K1 * c0) / 2 by ring, hK1c]; ring
  have i2 : η * X1 * S1 ≤ η * X1 * (c1 / 2) := mul_le_mul_of_nonneg_left h3.le (by positivity)
  have i3 : η * X1 * (X0 * inverseFrameSqNorm e y * K') ≤ η * X1 * (-c1 / 2) :=
    mul_le_mul_of_nonneg_left h5.le (by positivity)
  have i4 : 0 ≤ K' * K1 * X0 * P0 := by positivity
  have i5 : 0 ≤ K' * X0 := by positivity
  nlinarith [i1, i1', i2, i3, i4, i5]

end InverseFrameBarrier
end MonopoleEquations
