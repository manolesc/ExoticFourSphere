import MonopoleEquations.BubblingCompactness.FrameDistanceSquaredPerturbation
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusBarrier

theorem frameSumSecondDeriv_add (hL : FrameSumSecondDerivRules) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {u v : RealFourSpace → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) {x : RealFourSpace} (hx : x ∈ U) :
    frameSumSecondDeriv e (fun y => u y + v y) x = frameSumSecondDeriv e u x + frameSumSecondDeriv e v x :=
  ((hL e U he).2.1 u v hu hv x hx).2

theorem directionalDeriv_const (e : Frame) (i : Fin 4) (c : ℝ) : e.directionalDeriv i (fun _ : RealFourSpace => c) = fun _ => 0 := by
  funext x; simp [Frame.directionalDeriv]

theorem frameSumSecondDeriv_const (e : Frame) (c : ℝ) (x : RealFourSpace) : frameSumSecondDeriv e (fun _ => c) x = 0 := by
  simp [frameSumSecondDeriv, directionalDeriv_const]

theorem frameSumSecondDeriv_const_mul (hL : FrameSumSecondDerivRules) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {u : RealFourSpace → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (c : ℝ) {x : RealFourSpace} (hx : x ∈ U) :
    frameSumSecondDeriv e (fun y => c * u y) x = c * frameSumSecondDeriv e u x := by
  have h := ((hL e U he).2.1 (fun _ => c) u contDiffOn_const hu x hx).1
  rw [h, frameSumSecondDeriv_const]
  simp [directionalDeriv_const]

theorem contDiffOn_rpow_Ioi (p : ℝ) : ContDiffOn ℝ ∞ (fun t : ℝ => t ^ p) (Ioi 0) :=
  fun _ ht => (Real.contDiffAt_rpow_const_of_ne (ne_of_gt ht)).contDiffWithinAt

theorem contDiffOn_frameDistSq_rpow (e : Frame) (z : RealFourSpace) {U : Set RealFourSpace} (hU : ∀ y ∈ U, 0 < frameDistSq e z y) (p : ℝ) :
    ContDiffOn ℝ ∞ (fun y => frameDistSq e z y ^ p) U :=
  (contDiffOn_rpow_Ioi p).comp (contDiff_frameDistSq e z).contDiffOn (fun y hy => hU y hy)

theorem deriv_deriv_rpow (p t : ℝ) (ht : 0 < t) :
    deriv (deriv fun s : ℝ => s ^ p) t = p * ((p - 1) * t ^ (p - 2)) := by
  rw [Real.deriv_rpow_const', deriv_const_mul_field']
  show p * deriv (fun x : ℝ => x ^ (p - 1)) t = _
  rw [Real.deriv_rpow_const, show p - 1 - 1 = p - 2 by ring]

theorem frameSumSecondDeriv_frameDistSq_rpow (hL : FrameSumSecondDerivRules) {e : Frame} (z : RealFourSpace) {U : Set RealFourSpace} (he : e.IsSmoothOn U)
    (hU : ∀ y ∈ U, 0 < frameDistSq e z y) (p : ℝ) {x : RealFourSpace} (hx : x ∈ U) :
    frameSumSecondDeriv e (fun y => frameDistSq e z y ^ p) x = frameDistSq e z x ^ (p - 1) *
      (p * frameSumSecondDeriv e (frameDistSq e z) x + p * (p - 1) * (frameGradientSq e (frameDistSq e z) x / frameDistSq e z x)) := by
  have hq := hU x hx
  have h := ((hL e U he).2.2.1 (frameDistSq e z) (fun t => t ^ p) (Ioi 0) isOpen_Ioi (contDiffOn_rpow_Ioi p)
    (contDiff_frameDistSq e z).contDiffOn (fun y hy => hU y hy) x hx).1
  have h2 : frameDistSq e z x ^ (p - 2) = frameDistSq e z x ^ (p - 1) / frameDistSq e z x := by
    rw [← Real.rpow_sub_one hq.ne']; ring_nf
  rw [h, Real.deriv_rpow_const, deriv_deriv_rpow p _ hq, h2]
  field_simp

theorem isSmoothOn_ball_diff_center {e : Frame} {z : RealFourSpace} {R : ℝ} (he : e.IsSmoothOn (ball z R)) :
    e.IsSmoothOn (ball z R \ {z}) :=
  ⟨isOpen_ball.sdiff isClosed_singleton, he.contDiffOn.mono sdiff_subset, fun x hx => he.isInvertible x hx.1⟩

theorem frameDistSq_pos_of_mem_ball_diff_center {e : Frame} {z : RealFourSpace} {R : ℝ} (hR : 0 < R) (he : e.IsSmoothOn (ball z R)) :
    ∀ y ∈ ball z R \ {z}, 0 < frameDistSq e z y := fun _ hy =>
  frameDistSq_pos (he.isInvertible z (mem_ball_self hR)) (by simpa using hy.2)

theorem frameSumSecondDeriv_frameDistSq_rpow_le (hL : FrameSumSecondDerivRules) {e : Frame} {z : RealFourSpace} {R K α p : ℝ} (hR : 0 < R)
    (he : e.IsSmoothOn (ball z R)) (hB : FrameBoundedOn e (ball z R) 1 K) {y : RealFourSpace} (hy : y ∈ ball z R)
    (hyz : y ≠ z) (hα0 : 0 < α) (hα1 : α < 1) (hp1 : α / 2 - 1 ≤ p) (hp2 : p ≤ -(α / 2))
    (hr : 128 * max K 1 ^ 4 * ‖y - z‖ ≤ α * (2 - α) / 2) :
    frameSumSecondDeriv e (fun x => frameDistSq e z x ^ p) y ≤ -(α * (2 - α) / 2) * (frameDistSq e z y ^ p / frameDistSq e z y) := by
  have hU := frameDistSq_pos_of_mem_ball_diff_center hR he
  have hyU : y ∈ ball z R \ {z} := ⟨hy, hyz⟩
  have hQ := hU y hyU
  have hK24 := max_one_sq_le_pow_four K
  have hr0 : 0 ≤ ‖y - z‖ := norm_nonneg _
  have hK4 : 1 ≤ max K 1 ^ 4 := one_le_pow₀ (one_le_max_one K)
  have hd : max K 1 ^ 2 * ‖y - z‖ ≤ 1 := by
    have h1 : max K 1 ^ 2 * ‖y - z‖ ≤ max K 1 ^ 4 * ‖y - z‖ := mul_le_mul_of_nonneg_right hK24 hr0
    nlinarith
  have E1 := abs_frameSumSecondDeriv_frameDistSq_sub_le hL hR he hB hy hd
  have E2 := abs_frameGradientSq_frameDistSq_sub_le hR he hB hy hd
  rw [frameSumSecondDeriv_frameDistSq_rpow hL z (isSmoothOn_ball_diff_center he) hU p hyU]
  set Q := frameDistSq e z y
  set Lq := frameSumSecondDeriv e (frameDistSq e z) y
  set G := frameGradientSq e (frameDistSq e z) y
  set r := ‖y - z‖
  set K1 := max K 1
  have hE2 : |G / Q - 4| ≤ 48 * K1 ^ 2 * r := by
    have : G / Q - 4 = (G - 4 * Q) / Q := by field_simp
    rw [this, abs_div, abs_of_pos hQ, div_le_iff₀ hQ]; exact E2
  rw [abs_le] at E1 hE2
  set F := G / Q
  have hsq : (2 * p + 1) ^ 2 ≤ (1 - α) ^ 2 := sq_le_sq' (by linarith) (by linarith)
  have hA2 : 48 * K1 ^ 2 * r ≤ 48 * K1 ^ 4 * r := by nlinarith
  have hS : p * Lq + p * (p - 1) * F ≤ -(α * (2 - α) / 2) := by
    have a1 : p * (Lq - 8) ≤ 32 * K1 ^ 4 * r := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ -p) (by linarith : 0 ≤ 32 * K1 ^ 4 * r + (Lq - 8)),
        mul_nonneg (by linarith : 0 ≤ 1 + p) (by linarith : 0 ≤ 32 * K1 ^ 4 * r)]
    have hP0 : 0 ≤ p * (p - 1) := by nlinarith
    have hpmul : p * (p - 1) ≤ 2 := by nlinarith
    have a2 : p * (p - 1) * (F - 4) ≤ 2 * (48 * K1 ^ 2 * r) := by
      nlinarith [mul_nonneg hP0 (by linarith : 0 ≤ 48 * K1 ^ 2 * r - (F - 4)),
        mul_nonneg (by linarith : 0 ≤ 2 - p * (p - 1)) (by linarith : 0 ≤ 48 * K1 ^ 2 * r)]
    nlinarith
  have hX : 0 < Q ^ (p - 1) := Real.rpow_pos_of_pos hQ _
  calc Q ^ (p - 1) * (p * Lq + p * (p - 1) * F) ≤ Q ^ (p - 1) * (-(α * (2 - α) / 2)) :=
        mul_le_mul_of_nonneg_left hS hX.le
    _ = -(α * (2 - α) / 2) * (Q ^ p / Q) := by rw [Real.rpow_sub_one hQ.ne']; ring

end AnnulusBarrier
end MonopoleEquations
