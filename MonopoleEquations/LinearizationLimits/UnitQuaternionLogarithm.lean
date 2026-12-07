import MonopoleEquations.LinearizationLimits.StabilizerRealPart
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.SmallStabilizerLogarithm

def arccosDivSqrtOneSubSq (ρ : ℝ) : ℝ := Real.arccos ρ / Real.sqrt (1 - ρ ^ 2)

theorem arccosDivSqrtOneSubSq_nonneg (ρ : ℝ) : 0 ≤ arccosDivSqrtOneSubSq ρ := div_nonneg (Real.arccos_nonneg ρ) (Real.sqrt_nonneg _)

theorem arccosDivSqrtOneSubSq_mul_sqrt_le_arccos (ρ : ℝ) : arccosDivSqrtOneSubSq ρ * Real.sqrt (1 - ρ ^ 2) ≤ Real.arccos ρ := by
  rcases eq_or_ne (Real.sqrt (1 - ρ ^ 2)) 0 with h | h
  · rw [h, mul_zero]; exact Real.arccos_nonneg ρ
  · rw [arccosDivSqrtOneSubSq, div_mul_cancel₀ _ h]

theorem quaternion_sq_coords_sum_eq_one_of_norm_eq_one (q : ℍ) (hq : ‖q‖ = 1) : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
  rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hq, mul_one]

theorem quaternion_exp_scaled_im_eq_self (q : ℍ) (hq : ‖q‖ = 1) (hre : -1 < q.re) :
    NormedSpace.exp (((arccosDivSqrtOneSubSq q.re : ℝ) : ℍ) * (q - (q.re : ℍ))) = q := by
  have h1 := quaternion_sq_coords_sum_eq_one_of_norm_eq_one q hq
  set S := Real.sqrt (1 - q.re ^ 2) with hS
  have hnorm : ‖q - (q.re : ℍ)‖ = S := by
    have e : ‖q - (q.re : ℍ)‖ ^ 2 = 1 - q.re ^ 2 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; simp; linarith
    rw [hS, ← e, Real.sqrt_sq (norm_nonneg _)]
  have hre0 : ((((arccosDivSqrtOneSubSq q.re : ℝ) : ℍ) * (q - (q.re : ℍ)))).re = 0 := by simp
  rw [Quaternion.exp_of_re_eq_zero _ hre0]
  have hp : ‖((arccosDivSqrtOneSubSq q.re : ℝ) : ℍ) * (q - (q.re : ℍ))‖ = arccosDivSqrtOneSubSq q.re * S := by
    rw [norm_mul, Quaternion.norm_coe, hnorm, Real.norm_eq_abs, abs_of_nonneg (arccosDivSqrtOneSubSq_nonneg _)]
  rw [hp]
  rcases eq_or_ne S 0 with h0 | h0
  · have hq0 : q - (q.re : ℍ) = 0 := by rw [← norm_eq_zero, hnorm, h0]
    have hsq : q.re ^ 2 = 1 := by
      have := congrArg (fun x => x ^ 2) h0; simp only [hS] at this
      rw [Real.sq_sqrt (by nlinarith)] at this; linarith
    have hr1 : q.re = 1 := by nlinarith
    have hq1 : q = (q.re : ℍ) := sub_eq_zero.mp hq0
    rw [hq0, mul_zero, smul_zero, add_zero, h0, mul_zero, Real.cos_zero, hq1]; simp [hr1]
  · have hSpos : 0 < S := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    have hcS : arccosDivSqrtOneSubSq q.re * S = Real.arccos q.re := by rw [arccosDivSqrtOneSubSq, ← hS, div_mul_cancel₀ _ h0]
    have hlt : q.re < 1 := by
      by_contra hc; push Not at hc
      apply h0; rw [hS]; apply Real.sqrt_eq_zero'.mpr; nlinarith
    have hac : 0 < Real.arccos q.re := Real.arccos_pos.mpr hlt
    rw [hcS, Real.cos_arccos (by linarith) (by linarith), Real.sin_arccos, ← hS]
    have : (S / Real.arccos q.re) • (((arccosDivSqrtOneSubSq q.re : ℝ) : ℍ) * (q - (q.re : ℍ))) = q - (q.re : ℍ) := by
      rw [← Quaternion.coe_mul_eq_smul, ← mul_assoc, ← Quaternion.coe_mul]
      have : S / Real.arccos q.re * arccosDivSqrtOneSubSq q.re = 1 := by
        rw [arccosDivSqrtOneSubSq, ← hS]; field_simp
      rw [this]; simp
    rw [this]; abel

theorem complex_re_sq_add_im_sq_eq_one (z : ℂ) (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
  have := Complex.sq_norm z; rw [hz, Complex.normSq_apply] at this; nlinarith

theorem cos_sin_scaled_im_eq_re_im (z : ℂ) (hz : ‖z‖ = 1) (hre : -1 < z.re) :
    Real.cos (arccosDivSqrtOneSubSq z.re * z.im) = z.re ∧ Real.sin (arccosDivSqrtOneSubSq z.re * z.im) = z.im := by
  have h1 := complex_re_sq_add_im_sq_eq_one z hz
  have hS : Real.sqrt (1 - z.re ^ 2) = |z.im| := by
    rw [show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  have hle : -1 ≤ z.re := hre.le
  have hle1 : z.re ≤ 1 := by nlinarith
  rcases lt_trichotomy z.im 0 with h | h | h
  · have e : arccosDivSqrtOneSubSq z.re * z.im = -Real.arccos z.re := by
      rw [arccosDivSqrtOneSubSq, hS, abs_of_neg h, div_neg, neg_mul, div_mul_cancel₀ _ h.ne]
    rw [e, Real.cos_neg, Real.sin_neg, Real.cos_arccos hle hle1, Real.sin_arccos, hS, abs_of_neg h]
    exact ⟨rfl, by ring⟩
  · have hr : z.re = 1 := by rw [h] at h1; nlinarith
    rw [h, mul_zero, Real.cos_zero, Real.sin_zero, hr]; exact ⟨rfl, rfl⟩
  · have e : arccosDivSqrtOneSubSq z.re * z.im = Real.arccos z.re := by
      rw [arccosDivSqrtOneSubSq, hS, abs_of_pos h]; field_simp
    rw [e, Real.cos_arccos hle hle1, Real.sin_arccos, hS, abs_of_pos h]
    exact ⟨rfl, rfl⟩

theorem complex_exp_scaled_im_eq_self (z : ℂ) (hz : ‖z‖ = 1) (hre : -1 < z.re) :
    NormedSpace.exp (((arccosDivSqrtOneSubSq z.re : ℝ) : ℂ) * (z - (z.re : ℂ))) = z := by
  have h1 := complex_re_sq_add_im_sq_eq_one z hz
  rw [← Complex.exp_eq_exp_ℂ]
  have hS : Real.sqrt (1 - z.re ^ 2) = |z.im| := by
    rw [show 1 - z.re ^ 2 = z.im ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  apply Complex.ext
  · rw [Complex.exp_re]; simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, sub_self, mul_zero, zero_mul, sub_zero, add_zero, Real.exp_zero, one_mul]
    exact (cos_sin_scaled_im_eq_re_im z hz hre).1
  · rw [Complex.exp_im]; simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, sub_self, mul_zero, zero_mul, sub_zero, add_zero, Real.exp_zero, one_mul]
    exact (cos_sin_scaled_im_eq_re_im z hz hre).2

end MonopoleEquations.SmallStabilizerLogarithm
