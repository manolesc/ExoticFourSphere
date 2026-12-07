import MonopoleEquations.ControlledCharts.GluedFrameCarrying
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
open scoped Topology Real ENNReal
open Set Metric Filter MeasureTheory FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FaceVolumeFiniteness
open MonopoleEquations.BubbleGluing

theorem lintegral_eq_ofReal_sq_mul_lintegral_smul (f : ℂ → ℝ≥0∞) {l : ℝ} (hl : 0 < l) :
    ∫⁻ z, f z = ENNReal.ofReal (l ^ 2) * ∫⁻ z, f (l • z) := by
  have hm := Measure.map_addHaar_smul (volume : Measure ℂ) hl.ne'
  have he : MeasurableEmbedding (fun z : ℂ => l • z) :=
    (Homeomorph.smulOfNeZero l hl.ne').measurableEmbedding
  rw [← he.lintegral_map, hm, lintegral_smul_measure, Complex.finrank_real_complex, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), abs_of_pos (by positivity), mul_inv_cancel₀ (by positivity),
    ENNReal.ofReal_one, one_mul]

theorem lintegral_normal_density_le [Fact LIntegralProductFormulas] (A S m g : ℝ) (hAS : 0 < A + S) (hm : 0 < m) :
    ∫⁻ ν : ℂ, (if S < m * (-Real.log ‖ν‖ + g) then
      ENNReal.ofReal (A ^ 2 / ((A + m * (-Real.log ‖ν‖ + g)) ^ 2 * ‖ν‖ ^ 2)) else 0) ≤
    ENNReal.ofReal (A ^ 2 / m ^ 2) * ENNReal.ofReal (2 * π / ((A + S) / m)) := by
  set l := Real.exp (A / m + g) with hl_def
  have hl : 0 < l := Real.exp_pos _
  set r := Real.exp (-((A + S) / m)) with hr_def
  have hr0 : 0 < r := Real.exp_pos _
  have hquot_pos : 0 < (A + S) / m := div_pos hAS hm
  have hr1 : r < 1 := by rw [hr_def, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  have hcusp := (Fact.out : LIntegralProductFormulas).lintegral_ball_cusp_density r hr0 hr1
  have hlogr : -Real.log r = (A + S) / m := by rw [hr_def, Real.log_exp, neg_neg]
  rw [hlogr] at hcusp
  rw [lintegral_eq_ofReal_sq_mul_lintegral_smul _ hl, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hcusp,
    ← lintegral_indicator measurableSet_ball, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  by_cases hz : z = 0
  · subst hz; simp
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hn : ‖l • z‖ = l * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hl.le]
  have hlog : Real.log (l * ‖z‖) = A / m + g + Real.log ‖z‖ := by
    rw [Real.log_mul hl.ne' hz'.ne', hl_def, Real.log_exp]
  have hraw : m * (-Real.log (l * ‖z‖) + g) = -A - m * Real.log ‖z‖ := by
    rw [hlog]; field_simp; ring
  simp only [hn, hraw]
  split_ifs with hc
  · have hlz : Real.log ‖z‖ < -((A + S) / m) := by
      rw [← neg_div, lt_div_iff₀ hm]; linarith
    have hzr : z ∈ ball (0 : ℂ) r := by
      rw [mem_ball_zero_iff, hr_def, ← Real.exp_log hz']; exact Real.exp_lt_exp.2 hlz
    have hL : Real.log ‖z‖ ≠ 0 := (by linarith : Real.log ‖z‖ < 0).ne
    rw [indicator_of_mem hzr, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply le_of_eq; congr 1
    rw [show A + (-A - m * Real.log ‖z‖) = -(m * Real.log ‖z‖) by ring]
    field_simp
  · simp

theorem exp_neg_two_mul_log (x : ℝ) (hx : 0 < x) : Real.exp (-2 * Real.log x) = (x ^ 2)⁻¹ := by
  rw [show -2 * Real.log x = -Real.log (x ^ 2) by rw [Real.log_pow]; push_cast; ring, Real.exp_neg,
    Real.exp_log (by positivity)]

end MonopoleEquations.FaceVolumeFiniteness
