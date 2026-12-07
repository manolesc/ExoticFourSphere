import MonopoleEquations.WeightedAnalysis.GenericPerturbations
import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology ContDiff
open Filter MeasureTheory Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations hiding radialCutoff puncturedPlane
open WeightedPuncturedPlane ModelDeformationComplex
namespace PuncturedPlaneJetWeights

section
variable [hG : Fact ScaleFunctionsProperties]
include hG

theorem lengthScale_pos (z : ℂ) : 0 < lengthScale z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).1
theorem lengthScale_le_one (z : ℂ) : lengthScale z ≤ 1 := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.1
theorem one_le_slowWeight (z : ℂ) : 1 ≤ slowWeight z := ((Fact.out : ScaleFunctionsProperties).2.2.1 z).2.2.1
theorem lengthScale_le_two_mul_norm_of_mem_puncturedPlane (z : ℂ) (hz : z ∈ originComplement) : lengthScale z ≤ 2 * ‖z‖ := ((Fact.out : ScaleFunctionsProperties).2.2.2.1 z hz).1
theorem min_norm_one_le_lengthScale_of_mem_puncturedPlane (z : ℂ) (hz : z ∈ originComplement) : min ‖z‖ 1 ≤ lengthScale z := ((Fact.out : ScaleFunctionsProperties).2.2.2.1 z hz).2.1
theorem cutoff_nonneg_and_le_one (z : ℂ) : 0 ≤ diskCutoff z ∧ diskCutoff z ≤ 1 := ⟨((Fact.out : ScaleFunctionsProperties).2.1 z).1, ((Fact.out : ScaleFunctionsProperties).2.1 z).2.1⟩
theorem cutoff_eq_zero_of_one_le_norm (z : ℂ) (h : 1 ≤ ‖z‖) : diskCutoff z = 0 := ((Fact.out : ScaleFunctionsProperties).2.1 z).2.2.2 h
theorem isWeight_lengthScale : IsWeight lengthScale := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.1
theorem isWeight_slowWeight : IsWeight slowWeight := (Fact.out : ScaleFunctionsProperties).2.2.2.2.2.2.1

theorem norm_two_mul (z : ℂ) : ‖2 * z‖ = 2 * ‖z‖ := by simp

theorem cutoff_two_mul_eq_zero_of_half_le_norm (z : ℂ) (h : 1 / 2 ≤ ‖z‖) : diskCutoff (2 * z) = 0 :=
  cutoff_eq_zero_of_one_le_norm _ (by rw [norm_two_mul]; linarith)

theorem norm_le_lengthScale_of_norm_le_one (z : ℂ) (hz : z ∈ originComplement) (h1 : ‖z‖ ≤ 1) : ‖z‖ ≤ lengthScale z := by
  have := min_norm_one_le_lengthScale_of_mem_puncturedPlane z hz; rwa [min_eq_left h1] at this

theorem half_le_lengthScale_of_half_le_norm (z : ℂ) (h : 1 / 2 ≤ ‖z‖) : 1 / 2 ≤ lengthScale z := by
  have hz : z ∈ originComplement := by
    show z ≠ 0; intro h0; rw [h0, norm_zero] at h; linarith
  have := min_norm_one_le_lengthScale_of_mem_puncturedPlane z hz
  rcases le_total ‖z‖ 1 with h1 | h1
  · rw [min_eq_left h1] at this; linarith
  · rw [min_eq_right h1] at this; linarith

theorem doubledLengthScale_bounds_of_norm_le_one (z : ℂ) (hz : z ∈ originComplement) (h1 : ‖z‖ ≤ 1) : ‖z‖ ≤ doubledLengthScale z ∧ doubledLengthScale z ≤ 4 * ‖z‖ := by
  have hz2 : 2 * z ∈ originComplement := by
    show 2 * z ≠ 0; exact mul_ne_zero two_ne_zero hz
  have e1 := lengthScale_le_two_mul_norm_of_mem_puncturedPlane _ hz2
  have e2 := min_norm_one_le_lengthScale_of_mem_puncturedPlane _ hz2
  rw [norm_two_mul] at e1 e2
  unfold doubledLengthScale
  refine ⟨?_, by linarith⟩
  rcases le_total (2 * ‖z‖) 1 with h | h
  · rw [min_eq_left h] at e2; linarith [norm_nonneg z]
  · rw [min_eq_right h] at e2; linarith

theorem slowWeight_le_two_add_norm (z : ℂ) (h : 1 / 2 ≤ ‖z‖) : slowWeight z ≤ 2 + ‖z‖ := by
  have hr : 0 < ‖z‖ := by linarith
  have hlog : -1 ≤ Real.log ‖z‖ := by
    have := Real.one_sub_inv_le_log_of_pos hr
    have : ‖z‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hr (by norm_num)]; linarith
    linarith
  obtain ⟨c0, c1⟩ := cutoff_nonneg_and_le_one z
  have hs : √(1 + ‖z‖ ^ 2) ≤ 1 + ‖z‖ := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  unfold slowWeight
  nlinarith [mul_nonneg c0 (by linarith : (0:ℝ) ≤ Real.log ‖z‖ + 1)]
end

theorem rpow_le_mul_exp (x q d : ℝ) (hx : 0 < x) (hq : 0 < q) (hd : 0 < d) :
    x ^ q ≤ (q / d) ^ q * Real.exp (d * x) := by
  have ht : d * x / q ≤ Real.exp (d * x / q) := by linarith [Real.add_one_le_exp (d * x / q)]
  have h1 : x ≤ q / d * Real.exp (d * x / q) := by
    calc x = q / d * (d * x / q) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)
  calc x ^ q ≤ (q / d * Real.exp (d * x / q)) ^ q := Real.rpow_le_rpow hx.le h1 hq.le
    _ = (q / d) ^ q * Real.exp (d * x) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul]
      congr 2; field_simp

theorem rpow_le_four_pow_abs_mul_rpow (x y a : ℝ) (hx : 0 < x) (hy : 0 < y) (h1 : x ≤ 4 * y) (h2 : y ≤ 4 * x) :
    x ^ a ≤ (4 : ℝ) ^ |a| * y ^ a := by
  have hxy : x ^ a = (x / y) ^ a * y ^ a := by
    rw [Real.div_rpow hx.le hy.le, div_mul_cancel₀]; exact (Real.rpow_pos_of_pos hy a).ne'
  rw [hxy]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hy a).le
  have hq : 0 < x / y := div_pos hx hy
  rw [Real.rpow_def_of_pos hq, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 4)]
  apply Real.exp_le_exp.mpr
  have hl1 : Real.log (x / y) ≤ Real.log 4 :=
    Real.log_le_log hq (by rw [div_le_iff₀ hy]; linarith)
  have hl2 : -Real.log 4 ≤ Real.log (x / y) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hy]; linarith)
  have habs : |Real.log (x / y)| ≤ Real.log 4 := abs_le.mpr ⟨hl2, hl1⟩
  calc Real.log (x / y) * a ≤ |Real.log (x / y) * a| := le_abs_self _
    _ = |Real.log (x / y)| * |a| := abs_mul _ _
    _ ≤ Real.log 4 * |a| := mul_le_mul_of_nonneg_right habs (abs_nonneg a)

end PuncturedPlaneJetWeights
end MonopoleEquations
