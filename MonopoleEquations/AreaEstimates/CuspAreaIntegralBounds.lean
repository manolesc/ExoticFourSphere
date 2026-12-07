import MonopoleEquations.AreaEstimates.GluingHypotheses
import MonopoleEquations.NeckMetricEstimates.OrientationReversingLoop
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open scoped Topology Real ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory Complex
noncomputable section
namespace MonopoleEquations.CuspAreaDecay

theorem det_smul_one_eq_normSq (c : ℂ) : (c • (1 : ℂ →L[ℝ] ℂ)).det = Complex.normSq c := by
  have : ((c • (1 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      (c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).restrictScalars ℝ := by
    ext z; simp
  rw [ContinuousLinearMap.det, this, LinearMap.det_restrictScalars]
  simp [Algebra.norm_complex_apply]

theorem lintegral_le_eight_pi_div_of_injOn (hPI : LIntegralProductFormulas) {f f' : ℂ → ℂ} {S : Set ℂ} {b : ℝ} (hb : 0 < b) (hS : MeasurableSet S)
    (hd : ∀ x ∈ S, HasDerivAt f (f' x) x) (hinj : InjOn f S) (hr : ∀ x ∈ S, ‖f x‖ ≤ Real.exp (-(b / 2)))
    (h : ℂ → ℝ≥0∞)
    (hh : ∀ x ∈ S, h x ≤ ENNReal.ofReal (Complex.normSq (f' x) / (‖f x‖ ^ 2 * Real.log ‖f x‖ ^ 2))) :
    ∫⁻ x in S, h x ≤ ENNReal.ofReal (8 * π / b) := by
  set g : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (1 / (‖z‖ ^ 2 * Real.log ‖z‖ ^ 2)) with hg
  have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun x hx => (hd x hx).complexToReal_fderiv.hasFDerivWithinAt) hinj g
  have h1 : ∫⁻ x in S, h x ≤ ∫⁻ x in S, ENNReal.ofReal |((f' x) • (1 : ℂ →L[ℝ] ℂ)).det| * g (f x) := by
    apply setLIntegral_mono' hS
    intro x hx
    refine (hh x hx).trans (le_of_eq ?_)
    rw [det_smul_one_eq_normSq, abs_of_nonneg (Complex.normSq_nonneg _), hg, ← ENNReal.ofReal_mul (Complex.normSq_nonneg _)]
    congr 1
    ring
  rw [← hcv] at h1
  have hr1 : Real.exp (-(b / 4)) < 1 := (Real.exp_lt_exp.2 (by linarith : -(b / 4) < 0)).trans_eq Real.exp_zero
  have h2 : f '' S ⊆ ball 0 (Real.exp (-(b / 4))) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff]
    exact (hr x hx).trans_lt (Real.exp_lt_exp.2 (by linarith))
  calc _ ≤ _ := h1
    _ ≤ ∫⁻ z in ball 0 (Real.exp (-(b / 4))), g z := lintegral_mono_set h2
    _ = ENNReal.ofReal (2 * π / -Real.log (Real.exp (-(b / 4)))) := hPI.lintegral_ball_cusp_density _ (Real.exp_pos _) hr1
    _ = _ := by
      rw [Real.log_exp]
      congr 1
      field_simp
      ring

theorem regularizedLogSincProfile_mem_Icc {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) : -Real.log 2 ≤ BubbleGluing.regularizedLogSincProfile y ∧ BubbleGluing.regularizedLogSincProfile y ≤ Real.log (π / 2) := by
  have hs1 : Real.sinc (π * y) ≤ 1 := Real.sinc_le_one _
  have hs2 : 2 / π ≤ Real.sinc (π * y) := by
    rcases h0.eq_or_lt with h | h
    · subst h; simp only [mul_zero, Real.sinc_zero]
      rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    · have hpy : 0 < π * y := mul_pos Real.pi_pos h
      rw [Real.sinc_of_ne_zero hpy.ne', le_div_iff₀ hpy]
      exact Real.mul_le_sin hpy.le (by nlinarith [Real.pi_pos])
  have hs0 : 0 < 2 / π := div_pos two_pos Real.pi_pos
  have hl1 : Real.log (1 - y) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hl2 : Real.log (1 / 2) ≤ Real.log (1 - y) := Real.log_le_log (by norm_num) (by linarith)
  have hl3 : Real.log (Real.sinc (π * y)) ≤ 0 := Real.log_nonpos (by linarith) hs1
  have hl4 : Real.log (2 / π) ≤ Real.log (Real.sinc (π * y)) := Real.log_le_log hs0 hs2
  have e1 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
  have e2 : Real.log (2 / π) = -Real.log (π / 2) := by rw [← Real.log_inv, inv_div]
  unfold BubbleGluing.regularizedLogSincProfile
  constructor <;> linarith

theorem exp_selfInteractionTerm_le {A t l : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hl : 0 ≤ l) (h : t * (A + l) ≤ 1 / 2) :
    Real.exp (BubbleGluing.selfInteractionTerm A t l) ≤ π * (A ^ 2 / (A + l) ^ 2) := by
  have hAl : 0 < A + l := by linarith
  have h0 : t * A ≤ 1 / 2 := le_trans (mul_le_mul_of_nonneg_left (by linarith) ht) h
  obtain ⟨a1, a2⟩ := regularizedLogSincProfile_mem_Icc (mul_nonneg ht hAl.le) h
  obtain ⟨b1, b2⟩ := regularizedLogSincProfile_mem_Icc (mul_nonneg ht hA.le) h0
  have e : -2 * Real.log ((A + l) / A) = Real.log (A ^ 2 / (A + l) ^ 2) := by
    rw [Real.log_div (by positivity : A ^ 2 ≠ 0) (by positivity : (A + l) ^ 2 ≠ 0), Real.log_div hAl.ne' hA.ne',
      Real.log_pow, Real.log_pow]
    push_cast; ring
  have e2 : Real.log (π / 2) + Real.log 2 = Real.log π := by
    rw [← Real.log_mul (by positivity) (by norm_num)]; congr 1; ring
  unfold BubbleGluing.selfInteractionTerm
  rw [e, add_sub_assoc, Real.exp_add, Real.exp_log (by positivity), mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc Real.exp (BubbleGluing.regularizedLogSincProfile (t * (A + l)) - BubbleGluing.regularizedLogSincProfile (t * A)) ≤ Real.exp (Real.log π) :=
        Real.exp_le_exp.2 (by linarith)
    _ = π := Real.exp_log Real.pi_pos

end MonopoleEquations.CuspAreaDecay
