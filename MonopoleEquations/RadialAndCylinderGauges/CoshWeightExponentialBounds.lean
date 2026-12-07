import Mathlib
import MonopoleEquations.RadialAndCylinderGauges.PlanarFieldEquations
open scoped ENNReal Topology
open MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations
namespace DerivativeBoundsAwayFromOrigin

theorem cosh_le_exp_abs_sub_mul_cosh (a b : ℝ) : Real.cosh a ≤ Real.exp |a - b| * Real.cosh b := by
  have h1 : |Real.sinh b| ≤ Real.cosh b := by
    have p := Real.cosh_add_sinh b
    have q := Real.cosh_sub_sinh b
    have := Real.exp_pos b
    have := Real.exp_pos (-b)
    rw [abs_le]; constructor <;> linarith
  have h2 : Real.cosh (a - b) + |Real.sinh (a - b)| = Real.exp |a - b| := by
    rw [Real.abs_sinh, ← Real.cosh_abs, Real.cosh_add_sinh]
  have hc := Real.cosh_pos b
  calc Real.cosh a = Real.cosh b * Real.cosh (a - b) + Real.sinh b * Real.sinh (a - b) := by
        rw [← Real.cosh_add, add_sub_cancel]
    _ ≤ Real.cosh b * Real.cosh (a - b) + Real.cosh b * |Real.sinh (a - b)| := by
        have : Real.sinh b * Real.sinh (a - b) ≤ |Real.sinh b| * |Real.sinh (a - b)| := by
          rw [← abs_mul]; exact le_abs_self _
        have : |Real.sinh b| * |Real.sinh (a - b)| ≤ Real.cosh b * |Real.sinh (a - b)| :=
          mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        linarith
    _ = Real.exp |a - b| * Real.cosh b := by rw [← h2]; ring

theorem coshWeight_le_exp_mul (z z' : ℂ) : coshWeight z ≤ Real.exp (2 * ‖z - z'‖) * coshWeight z' := by
  unfold coshWeight
  have h1 := cosh_le_exp_abs_sub_mul_cosh z.re z'.re
  have h2 := cosh_le_exp_abs_sub_mul_cosh z.im z'.im
  have r1 : |z.re - z'.re| ≤ ‖z - z'‖ := by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
  have r2 : |z.im - z'.im| ≤ ‖z - z'‖ := by rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
  have e : Real.exp |z.re - z'.re| * Real.exp |z.im - z'.im| ≤ Real.exp (2 * ‖z - z'‖) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have c1 := Real.cosh_pos z'.re
  have c2 := Real.cosh_pos z'.im
  have c3 := Real.cosh_pos z.im
  calc Real.cosh z.re * Real.cosh z.im
      ≤ (Real.exp |z.re - z'.re| * Real.cosh z'.re) * (Real.exp |z.im - z'.im| * Real.cosh z'.im) :=
        mul_le_mul h1 h2 c3.le (by positivity)
    _ = (Real.exp |z.re - z'.re| * Real.exp |z.im - z'.im|) * (Real.cosh z'.re * Real.cosh z'.im) := by ring
    _ ≤ Real.exp (2 * ‖z - z'‖) * (Real.cosh z'.re * Real.cosh z'.im) :=
        mul_le_mul_of_nonneg_right e (by positivity)

theorem continuous_coshWeight : Continuous coshWeight := by
  unfold coshWeight
  exact (Real.continuous_cosh.comp Complex.continuous_re).mul (Real.continuous_cosh.comp Complex.continuous_im)

theorem coshWeight_pos (z : ℂ) : 0 < coshWeight z := mul_pos (Real.cosh_pos _) (Real.cosh_pos _)

theorem measurable_iteratedFDerivNorm {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (v : ℂ → A) (hv : ContinuousOn v puncturedPlane) (j : ℕ) : Measurable fun z => iteratedFDerivNorm j v z := by
  cases j with
  | zero =>
    simp only [iteratedFDerivNorm, norm_iteratedFDeriv_zero]
    exact measurable_of_continuousOn_compl_singleton (0 : ℂ) hv.norm
  | succ j =>
    simp only [iteratedFDerivNorm, ← norm_fderiv_iteratedFDeriv]
    exact (measurable_fderiv ℝ (iteratedFDeriv ℝ j v)).norm

end DerivativeBoundsAwayFromOrigin
end MonopoleEquations
