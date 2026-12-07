import MonopoleEquations.BubblingCompactness.FrameDistanceSquaredPower
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusBarrier

def barrier (e : Frame) (z : RealFourSpace) (A1 A2 A3 η α β : ℝ) (y : RealFourSpace) : ℝ :=
  A1 * frameDistSq e z y ^ (α / 2 - 1) + A2 * frameDistSq e z y ^ (-(α / 2)) + A3 * frameDistSq e z y ^ (β / 2) +
    η * frameDistSq e z y ^ (-(1 / 2 : ℝ))

theorem contDiffOn_barrier (e : Frame) (z : RealFourSpace) {U : Set RealFourSpace} (hU : ∀ y ∈ U, 0 < frameDistSq e z y)
    (A1 A2 A3 η α β : ℝ) : ContDiffOn ℝ ∞ (barrier e z A1 A2 A3 η α β) U :=
  (((contDiffOn_const.mul (contDiffOn_frameDistSq_rpow e z hU _)).add
    (contDiffOn_const.mul (contDiffOn_frameDistSq_rpow e z hU _))).add
    (contDiffOn_const.mul (contDiffOn_frameDistSq_rpow e z hU _))).add
    (contDiffOn_const.mul (contDiffOn_frameDistSq_rpow e z hU _))

theorem frameSumSecondDeriv_add_le_of_le (hL : FrameSumSecondDerivRules) {e : Frame} {U : Set RealFourSpace} (he : e.IsSmoothOn U) {u v : RealFourSpace → ℝ}
    (hu : ContDiffOn ℝ ∞ u U) (hv : ContDiffOn ℝ ∞ v U) {x : RealFourSpace} (hx : x ∈ U) {c Q : ℝ}
    (h1 : frameSumSecondDeriv e u x ≤ -c * (u x / Q)) (h2 : frameSumSecondDeriv e v x ≤ -c * (v x / Q)) :
    frameSumSecondDeriv e (fun y => u y + v y) x ≤ -c * ((u x + v x) / Q) := by
  rw [frameSumSecondDeriv_add hL he hu hv hx, add_div]; linarith

theorem frameSumSecondDeriv_barrier_le (hL : FrameSumSecondDerivRules) {e : Frame} {z : RealFourSpace} {R K α β A1 A2 A3 η : ℝ} (hR : 0 < R)
    (he : e.IsSmoothOn (ball z R)) (hB : FrameBoundedOn e (ball z R) 1 K) {y : RealFourSpace} (hy : y ∈ ball z R)
    (hyz : y ≠ z) (hα0 : 0 < α) (hα1 : α < 1) (hβ1 : α - 2 ≤ β) (hβ2 : β ≤ -α)
    (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hA3 : 0 ≤ A3) (hη : 0 ≤ η)
    (hr : 128 * max K 1 ^ 4 * ‖y - z‖ ≤ α * (2 - α) / 2) :
    frameSumSecondDeriv e (barrier e z A1 A2 A3 η α β) y ≤
      -(α * (2 - α) / 2) * (barrier e z A1 A2 A3 η α β y / frameDistSq e z y) := by
  have hU := frameDistSq_pos_of_mem_ball_diff_center hR he
  have hS := isSmoothOn_ball_diff_center he
  have hyU : y ∈ ball z R \ {z} := ⟨hy, hyz⟩
  have term : ∀ A p : ℝ, 0 ≤ A → α / 2 - 1 ≤ p → p ≤ -(α / 2) →
      frameSumSecondDeriv e (fun x => A * frameDistSq e z x ^ p) y ≤ -(α * (2 - α) / 2) * (A * frameDistSq e z y ^ p / frameDistSq e z y) := by
    intro A p hA h1 h2
    rw [frameSumSecondDeriv_const_mul hL hS (contDiffOn_frameDistSq_rpow e z hU p) A hyU]
    have := frameSumSecondDeriv_frameDistSq_rpow_le hL hR he hB hy hyz hα0 hα1 h1 h2 hr
    have := mul_le_mul_of_nonneg_left this hA
    exact this.trans (le_of_eq (by ring))
  have c : ∀ A p : ℝ, ContDiffOn ℝ ∞ (fun x => A * frameDistSq e z x ^ p) (ball z R \ {z}) :=
    fun A p => contDiffOn_const.mul (contDiffOn_frameDistSq_rpow e z hU p)
  have s12 := frameSumSecondDeriv_add_le_of_le hL hS (c A1 (α / 2 - 1)) (c A2 (-(α / 2))) hyU
    (term A1 _ hA1 le_rfl (by linarith)) (term A2 _ hA2 (by linarith) le_rfl)
  have s123 := frameSumSecondDeriv_add_le_of_le hL hS ((c A1 (α / 2 - 1)).add (c A2 (-(α / 2)))) (c A3 (β / 2)) hyU s12
    (term A3 (β / 2) hA3 (by linarith) (by linarith))
  exact frameSumSecondDeriv_add_le_of_le hL hS (((c A1 (α / 2 - 1)).add (c A2 (-(α / 2)))).add (c A3 (β / 2)))
    (c η (-(1 / 2 : ℝ))) hyU s123 (term η (-(1 / 2 : ℝ)) hη (by linarith) (by linarith))

theorem rpow_le_mul_rpow_of_le_mul {x y K p : ℝ} (hx : 0 < x) (hy : 0 < y) (hK : 1 ≤ K) (hp1 : -1 ≤ p) (hp2 : p ≤ 0)
    (h : x ≤ K * y) : y ^ p ≤ K * x ^ p := by
  have h1 : (K * y) ^ p ≤ x ^ p := Real.rpow_le_rpow_of_nonpos hx h hp2
  rw [Real.mul_rpow (by linarith) hy.le] at h1
  have h2 : K ^ (-1 : ℝ) ≤ K ^ p := Real.rpow_le_rpow_of_exponent_le hK hp1
  rw [Real.rpow_neg_one] at h2
  have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy p
  have hK0 : 0 < K := by linarith
  have h3 : K⁻¹ * y ^ p ≤ x ^ p := le_trans (mul_le_mul_of_nonneg_right h2 hyp.le) h1
  have h4 : y ^ p = K * (K⁻¹ * y ^ p) := by
    rw [← mul_assoc, mul_inv_cancel₀ hK0.ne', one_mul]
  rw [h4]; exact mul_le_mul_of_nonneg_left h3 hK0.le

theorem sq_rpow_eq_rpow_two_mul {r : ℝ} (hr : 0 < r) (p : ℝ) : (r ^ 2) ^ p = r ^ (2 * p) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num

end AnnulusBarrier
end MonopoleEquations
