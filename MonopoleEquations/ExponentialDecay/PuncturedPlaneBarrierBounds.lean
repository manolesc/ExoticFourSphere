import MonopoleEquations.ExponentialDecay.PuncturedPlaneCombinedBarrier
open scoped ContDiff Topology
open Filter Metric
noncomputable section
namespace MonopoleEquations
namespace PuncturedPlaneBarrier
open PlanarFieldEquations

theorem inv_exp_le_expBarrier_le_exp {l R : ℝ} (hl : 0 < l) {z : ℂ} (hz : ‖z‖ ≤ R) :
    (Real.exp (l * R))⁻¹ ≤ expBarrier l z ∧ expBarrier l z ≤ Real.exp (l * R) := by
  have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  constructor
  · rw [← Real.exp_neg, expBarrier, Real.exp_le_exp]; nlinarith [h1.1]
  · rw [expBarrier, Real.exp_le_exp]; nlinarith [h1.2]

theorem abs_logBarrierDerivRe_le {z : ℂ} (hz : z ≠ 0) : |logBarrierDerivRe z| ≤ 2 / ‖z‖ := by
  have hn := norm_pos_iff.2 hz
  rw [logBarrierDerivRe, normSq_eq, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ‖z‖ ^ 2), abs_two,
    div_le_div_iff₀ (by positivity) hn]
  nlinarith [Complex.abs_re_le_norm z, mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (sq_nonneg ‖z‖)]

theorem abs_logBarrierDerivIm_le {z : ℂ} (hz : z ≠ 0) : |logBarrierDerivIm z| ≤ 2 / ‖z‖ := by
  have hn := norm_pos_iff.2 hz
  rw [logBarrierDerivIm, normSq_eq, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ‖z‖ ^ 2), abs_two,
    div_le_div_iff₀ (by positivity) hn]
  nlinarith [Complex.abs_im_le_norm z, mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (sq_nonneg ‖z‖)]

theorem add_le_barrier_drift_terms (Λ R d K n a b : ℝ) (z : ℂ) (hΛ : 0 < Λ) (hR : 0 < R) (hd : 0 < d) (hK : 0 ≤ K)
    (hz : z ≠ 0) (hzR : ‖z‖ ≤ R) (h1 : 1 ≤ Λ * n) (h2 : |a| + |b| ≤ Λ * ‖z‖) :
    K + d ≤ (K + d * (2 * Λ + 1)) * Real.exp (Λ * (Λ * R + 1) * R) / (Λ * (Λ * R + 1)) *
        ((Λ * (Λ * R + 1)) * expBarrier (Λ * (Λ * R + 1)) z) * (n * (Λ * (Λ * R + 1)) + a) +
      d * (a * logBarrierDerivRe z + b * logBarrierDerivIm z) := by
  have hn := norm_pos_iff.2 hz
  set l := Λ * (Λ * R + 1) with hl
  have hlp : 0 < l := by positivity
  set E := Real.exp (l * R) with hE
  have hEp : 0 < E := Real.exp_pos _
  obtain ⟨w1, -⟩ := inv_exp_le_expBarrier_le_exp hlp hzR
  set w := expBarrier l z with hw
  have hEw : 1 ≤ E * w := by
    have := mul_le_mul_of_nonneg_left w1 hEp.le
    rwa [mul_inv_cancel₀ hEp.ne'] at this
  have hA : 0 ≤ K + d * (2 * Λ + 1) := by positivity
  have h3 : 1 ≤ n * l + a := by
    have e1 : n * l = (Λ * n) * (Λ * R + 1) := by rw [hl]; ring
    have e2 : 1 * (Λ * R + 1) ≤ (Λ * n) * (Λ * R + 1) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have e3 : -a ≤ Λ * R := by
      have : |a| ≤ Λ * ‖z‖ := by linarith [abs_nonneg b]
      have h5 := neg_abs_le a
      have h6 : Λ * ‖z‖ ≤ Λ * R := mul_le_mul_of_nonneg_left hzR hΛ.le
      linarith
    linarith
  have h4 : (K + d * (2 * Λ + 1)) * E / l * (l * w) = (K + d * (2 * Λ + 1)) * (E * w) := by
    field_simp
  have h5 : K + d * (2 * Λ + 1) ≤ (K + d * (2 * Λ + 1)) * E / l * (l * w) * (n * l + a) := by
    rw [h4]
    have : 1 * 1 ≤ (E * w) * (n * l + a) := mul_le_mul hEw h3 (by norm_num) (by linarith)
    have := mul_le_mul_of_nonneg_left this hA
    nlinarith
  have h6 : -(2 * Λ) ≤ a * logBarrierDerivRe z + b * logBarrierDerivIm z := by
    have p1 : |a * logBarrierDerivRe z| ≤ |a| * (2 / ‖z‖) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_logBarrierDerivRe_le hz) (abs_nonneg _)
    have p2 : |b * logBarrierDerivIm z| ≤ |b| * (2 / ‖z‖) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_logBarrierDerivIm_le hz) (abs_nonneg _)
    have p3 : (|a| + |b|) * (2 / ‖z‖) ≤ Λ * ‖z‖ * (2 / ‖z‖) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have p4 : Λ * ‖z‖ * (2 / ‖z‖) = 2 * Λ := by field_simp
    have p5 := neg_abs_le (a * logBarrierDerivRe z)
    have p6 := neg_abs_le (b * logBarrierDerivIm z)
    nlinarith
  have h7 := mul_le_mul_of_nonneg_left h6 hd.le
  nlinarith
end PuncturedPlaneBarrier
end MonopoleEquations
