import Mathlib
open Real
noncomputable section
namespace MonopoleEquations.StripHeightEstimates

theorem pi_div_sub_abs_le_mul_exp_neg_abs_arsinh_tan {l X : ℝ} (hl : 0 < l) (hX : |X| < π / l) :
    π / l - |X| ≤ 2 * π / l * Real.exp (-|Real.arsinh (Real.tan (l * X / 2))|) := by
  set u := l * X / 2 with hu
  have hau : |u| = l * |X| / 2 := by
    rw [hu, abs_div, abs_mul, abs_of_pos hl, abs_two]
  have hlX : l * |X| < π := by
    have := mul_lt_mul_of_pos_left hX hl
    rwa [mul_div_cancel₀ _ hl.ne'] at this
  have hu2 : |u| < π / 2 := by rw [hau]; linarith
  have hcos : 0 < Real.cos u := by
    rw [← Real.cos_abs]
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [abs_nonneg u, Real.pi_pos]
  set y := Real.tan u with hy
  have hsq : √(1 + y ^ 2) = 1 / Real.cos u := by
    have h1 : 1 + y ^ 2 = (1 / Real.cos u) ^ 2 := by
      rw [hy, Real.tan_eq_sin_div_cos]
      field_simp
      nlinarith [Real.sin_sq_add_cos_sq u]
    rw [h1, Real.sqrt_sq (by positivity)]
  have hexp : Real.exp (|Real.arsinh y|) ≤ 2 / Real.cos u := by
    have e1 := Real.exp_arsinh y
    have e2 := Real.exp_arsinh (-y)
    rw [Real.arsinh_neg, neg_sq] at e2
    have : Real.exp (|Real.arsinh y|) ≤ Real.exp (Real.arsinh y) + Real.exp (-Real.arsinh y) := by
      rcases abs_cases (Real.arsinh y) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
        linarith [Real.exp_pos (Real.arsinh y), Real.exp_pos (-Real.arsinh y)]
    rw [e1, e2, hsq] at this
    have : Real.exp (|Real.arsinh y|) ≤ 2 * (1 / Real.cos u) := by nlinarith
    simpa [div_eq_mul_inv] using this
  have hexp' : Real.cos u / 2 ≤ Real.exp (-|Real.arsinh y|) := by
    rw [Real.exp_neg]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
    have hp := Real.exp_pos (|Real.arsinh y|)
    rw [le_div_iff₀ hcos] at hexp
    have : Real.cos u * Real.exp (|Real.arsinh y|) ≤ 2 := by linarith
    calc Real.cos u = Real.cos u * Real.exp (|Real.arsinh y|) * (Real.exp (|Real.arsinh y|))⁻¹ := by
          field_simp
      _ ≤ 2 * (Real.exp (|Real.arsinh y|))⁻¹ := by
          apply mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hp.le)
      _ = (Real.exp |Real.arsinh y|)⁻¹ * 2 := by ring
  have hjor : 2 / π * (π / 2 - |u|) ≤ Real.cos u := by
    have := Real.mul_le_sin (x := π / 2 - |u|) (by linarith) (by linarith [abs_nonneg u])
    rwa [Real.sin_pi_div_two_sub, Real.cos_abs] at this
  have hXu : |X| = 2 * |u| / l := by rw [hau]; field_simp
  rw [hXu]
  have hpi := Real.pi_pos
  have key : π / l - 2 * |u| / l = 2 / l * (π / 2 - |u|) := by field_simp
  rw [key]
  have h2 : 2 / l * (π / 2 - |u|) ≤ π / l * Real.cos u := by
    have : π / 2 - |u| ≤ π / 2 * Real.cos u := by
      have := mul_le_mul_of_nonneg_left hjor (by positivity : (0:ℝ) ≤ π / 2)
      rw [← mul_assoc, div_mul_div_comm, mul_comm π 2, mul_div_mul_left _ _ (two_ne_zero), div_self hpi.ne', one_mul] at this
      linarith
    calc 2 / l * (π / 2 - |u|) ≤ 2 / l * (π / 2 * Real.cos u) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = π / l * Real.cos u := by field_simp
  calc 2 / l * (π / 2 - |u|) ≤ π / l * Real.cos u := h2
    _ = 2 * π / l * (Real.cos u / 2) := by ring
    _ ≤ 2 * π / l * Real.exp (-|Real.arsinh y|) :=
        mul_le_mul_of_nonneg_left hexp' (by positivity)

theorem neg_log_tan_nonneg_and_le_mul_exp {ah M : ℝ} (hah : 0 < ah) (hM : ah ≤ M / 2) :
    0 ≤ -Real.log (Real.tan (π * ah / (2 * M))) ∧
      ah ≤ M * Real.exp (-(-Real.log (Real.tan (π * ah / (2 * M))))) := by
  have hMp : 0 < M := by linarith
  have hpi := Real.pi_pos
  set θ := π * ah / (2 * M) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ4 : θ ≤ π / 4 := by
    rw [hθ, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hθ2 : θ < π / 2 := by linarith
  have ht0 : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ0 hθ2
  have ht1 : Real.tan θ ≤ 1 := by
    rw [← Real.tan_pi_div_four]
    exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, hθ2⟩ ⟨by linarith, by linarith⟩ hθ4
  refine ⟨by rw [neg_nonneg]; exact Real.log_nonpos ht0.le ht1, ?_⟩
  rw [neg_neg, Real.exp_log ht0]
  have hle := Real.le_tan hθ0.le hθ2
  have : ah = 2 * M / π * θ := by rw [hθ]; field_simp
  rw [this]
  calc 2 * M / π * θ ≤ 2 * M / π * Real.tan θ := mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ M * Real.tan θ := by
        apply mul_le_mul_of_nonneg_right _ ht0.le
        rw [div_le_iff₀ hpi]; nlinarith [Real.pi_gt_three]

end MonopoleEquations.StripHeightEstimates
