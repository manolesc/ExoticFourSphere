import MonopoleEquations.ExponentialDecay.ExteriorUnitaryGaugeDecay
open scoped ContDiff Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
namespace ExpWeightedTailDecay
open PlanarFieldEquations

lemma cosh_le_exp_abs (x : ℝ) : Real.cosh x ≤ Real.exp |x| := by
  rw [← Real.cosh_abs, Real.cosh_eq]
  have := Real.exp_le_exp.2 (show -|x| ≤ |x| by linarith [abs_nonneg x])
  linarith

lemma coshWeight_pos (z : ℂ) : 0 < coshWeight z := by unfold coshWeight; positivity

lemma one_le_coshWeight (z : ℂ) : 1 ≤ coshWeight z := by
  unfold coshWeight; exact one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)

lemma coshWeight_le_exp_two_mul_norm (z : ℂ) : coshWeight z ≤ Real.exp (2 * ‖z‖) := by
  unfold coshWeight
  have a := cosh_le_exp_abs z.re
  have b := cosh_le_exp_abs z.im
  have a' : Real.exp |z.re| ≤ Real.exp ‖z‖ := Real.exp_le_exp.2 (Complex.abs_re_le_norm z)
  have b' : Real.exp |z.im| ≤ Real.exp ‖z‖ := Real.exp_le_exp.2 (Complex.abs_im_le_norm z)
  calc Real.cosh z.re * Real.cosh z.im ≤ Real.exp ‖z‖ * Real.exp ‖z‖ :=
        mul_le_mul (a.trans a') (b.trans b') (Real.cosh_pos _).le (Real.exp_pos _).le
    _ = Real.exp (2 * ‖z‖) := by rw [← Real.exp_add]; ring_nf

lemma cosh_le_exp_abs_sub_mul_cosh (a b : ℝ) : Real.cosh a ≤ Real.exp |a - b| * Real.cosh b := by
  have h : Real.cosh a = Real.cosh b * Real.cosh (a - b) + Real.sinh b * Real.sinh (a - b) := by
    rw [← Real.cosh_add]; ring_nf
  have h1 : |Real.sinh b| ≤ Real.cosh b := by
    rw [abs_le]; constructor <;> nlinarith [Real.cosh_sq b, Real.cosh_pos b, Real.sinh_lt_cosh b,
      Real.cosh_pos b, Real.sinh_sq b]
  have h2 : Real.cosh (a - b) + |Real.sinh (a - b)| = Real.exp |a - b| := by
    rcases le_total 0 (a - b) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sinh_nonneg_iff.2 h), Real.cosh_add_sinh]
    · rw [abs_of_nonpos h, abs_of_nonpos (Real.sinh_nonpos_iff.2 h), ← Real.cosh_neg, ← Real.sinh_neg,
        Real.cosh_add_sinh]
  have h3 : Real.sinh b * Real.sinh (a - b) ≤ Real.cosh b * |Real.sinh (a - b)| := by
    calc Real.sinh b * Real.sinh (a - b) ≤ |Real.sinh b * Real.sinh (a - b)| := le_abs_self _
      _ = |Real.sinh b| * |Real.sinh (a - b)| := abs_mul _ _
      _ ≤ Real.cosh b * |Real.sinh (a - b)| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  rw [h, ← h2]; nlinarith [Real.cosh_pos b]

lemma coshWeight_le_exp_two_mul_of_mem_ball {z₀ x : ℂ} (hx : x ∈ ball z₀ 1) : coshWeight z₀ ≤ Real.exp 2 * coshWeight x := by
  have hd : ‖z₀ - x‖ < 1 := by rw [mem_ball, dist_eq_norm] at hx; rwa [norm_sub_rev]
  have a := cosh_le_exp_abs_sub_mul_cosh z₀.re x.re
  have b := cosh_le_exp_abs_sub_mul_cosh z₀.im x.im
  have a' : Real.exp |z₀.re - x.re| ≤ Real.exp 1 := Real.exp_le_exp.2 (by
    have := Complex.abs_re_le_norm (z₀ - x); rw [Complex.sub_re] at this; linarith)
  have b' : Real.exp |z₀.im - x.im| ≤ Real.exp 1 := Real.exp_le_exp.2 (by
    have := Complex.abs_im_le_norm (z₀ - x); rw [Complex.sub_im] at this; linarith)
  unfold coshWeight
  have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  calc Real.cosh z₀.re * Real.cosh z₀.im
      ≤ (Real.exp 1 * Real.cosh x.re) * (Real.exp 1 * Real.cosh x.im) := by
        apply mul_le_mul
        · exact a.trans (mul_le_mul_of_nonneg_right a' (Real.cosh_pos _).le)
        · exact b.trans (mul_le_mul_of_nonneg_right b' (Real.cosh_pos _).le)
        · exact (Real.cosh_pos _).le
        · positivity
    _ = _ := by rw [e2]; ring

lemma exp_neg_mul_le_rpow_one_add {a : ℝ} (ha : 0 < a) (t : ℝ) (ht : 0 ≤ t) :
    Real.exp (-(a * t)) ≤ 6 * Real.exp a / a ^ 3 * (1 + t) ^ (-(3 : ℝ)) := by
  have h1 : 0 < 1 + t := by linarith
  have hr : (1 + t) ^ (-(3 : ℝ)) = ((1 + t) ^ 3)⁻¹ := by
    rw [Real.rpow_neg h1.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hP := Real.pow_div_factorial_le_exp (a * (1 + t)) (mul_nonneg ha.le h1.le) 3
  have hf : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hf] at hP
  have hE : Real.exp (-(a * t)) = Real.exp a / Real.exp (a * (1 + t)) := by
    rw [← Real.exp_sub]; ring_nf
  have hPpos : 0 < (a * (1 + t)) ^ 3 / 6 := by positivity
  rw [hE, hr]
  calc Real.exp a / Real.exp (a * (1 + t)) ≤ Real.exp a / ((a * (1 + t)) ^ 3 / 6) :=
        div_le_div_of_nonneg_left (Real.exp_pos _).le hPpos hP
    _ = _ := by field_simp

lemma integrable_exp_neg_mul_norm {a : ℝ} (ha : 0 < a) : Integrable (fun z : ℂ => Real.exp (-(a * ‖z‖))) := by
  have h3 : ((Module.finrank ℝ ℂ : ℕ) : ℝ) < 3 := by rw [Complex.finrank_real_complex]; norm_num
  refine ((integrable_one_add_norm (μ := (volume : Measure ℂ)) h3).const_mul (6 * Real.exp a / a ^ 3)).mono'
    (by fun_prop) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  exact exp_neg_mul_le_rpow_one_add ha _ (norm_nonneg z)

end ExpWeightedTailDecay
end MonopoleEquations
