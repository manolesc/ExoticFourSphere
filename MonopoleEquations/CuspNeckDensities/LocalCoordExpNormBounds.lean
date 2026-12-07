import MonopoleEquations.CuspNeckDensities.LocalCoordExpInverse
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LocalCoordExpInverse
open MonopoleEquations.SurfaceDegenerationHypotheses

lemma norm_exp_sub_one_sq (z : ℂ) : ‖exp z - 1‖ ^ 2 =
    (Real.exp z.re - 1) ^ 2 + 2 * Real.exp z.re * (1 - Real.cos z.im) := by
  rw [Complex.sq_norm, normSq_apply]
  simp only [sub_re, sub_im, exp_re, exp_im, one_re, one_im]
  have := Real.sin_sq_add_cos_sq z.im
  linear_combination (Real.exp z.re) ^ 2 * this

lemma norm_exp_add_one_sq (z : ℂ) : ‖exp z + 1‖ ^ 2 =
    (Real.exp z.re + 1) ^ 2 - 2 * Real.exp z.re * (1 - Real.cos z.im) := by
  rw [Complex.sq_norm, normSq_apply]
  simp only [add_re, add_im, exp_re, exp_im, one_re, one_im]
  have := Real.sin_sq_add_cos_sq z.im
  linear_combination (Real.exp z.re) ^ 2 * this

lemma norm_localCoordAtOne (w : ℂ) : ‖localCoordAtOne w‖ = 2 * ‖w - 1‖ / ‖w + 1‖ := by
  rw [localCoordAtOne_eq, norm_div, norm_mul]; norm_num

lemma sq_div_two_le_exp_add_exp_neg_sub_two (x : ℝ) : x ^ 2 / 2 ≤ Real.exp x + Real.exp (-x) - 2 := by
  rcases le_total 0 x with h | h
  · have := Real.quadratic_le_exp_of_nonneg h
    have := Real.add_one_le_exp (-x)
    linarith
  · have := Real.quadratic_le_exp_of_nonneg (neg_nonneg.2 h)
    have := Real.add_one_le_exp x
    nlinarith

lemma exp_add_exp_neg_sub_two_le_two_mul_sq {x : ℝ} (hx : |x| ≤ 1) : Real.exp x + Real.exp (-x) - 2 ≤ 2 * x ^ 2 := by
  have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hx)).2
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -x) (by rwa [abs_neg]))).2
  nlinarith

lemma mul_sq_le_one_sub_cos {y : ℝ} (hy : |y| ≤ 1) : 43 / 96 * y ^ 2 ≤ 1 - Real.cos y := by
  have h := (abs_le.1 (Real.cos_bound hy)).2
  have h4 : |y| ^ 4 = (y ^ 2) ^ 2 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]
  have hy2 : y ^ 2 ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
  rw [h4] at h
  nlinarith [sq_nonneg y]

lemma sq_norm_localCoordAtOne_exp_bounds (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖z‖ ^ 2 / 4 ≤ ‖localCoordAtOne (exp z)‖ ^ 2 ∧ ‖localCoordAtOne (exp z)‖ ^ 2 ≤ 9 / 4 * ‖z‖ ^ 2 := by
  set x := z.re; set y := z.im
  have hr : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  have hr1 : x ^ 2 + y ^ 2 ≤ 1 := by rw [← hr]; nlinarith [norm_nonneg z]
  have hx : |x| ≤ 1 := le_trans (abs_re_le_norm z) hz
  have hy : |y| ≤ 1 := le_trans (abs_im_le_norm z) hz
  set a := Real.exp x
  set b := Real.exp (-x)
  have hab : a * b = 1 := by rw [← Real.exp_add]; simp
  have ha : 0 < a := Real.exp_pos x
  set P := a + b - 2
  set s := 1 - Real.cos y
  have hP1 : x ^ 2 / 2 ≤ P := sq_div_two_le_exp_add_exp_neg_sub_two x
  have hP_le : P ≤ 2 * x ^ 2 := exp_add_exp_neg_sub_two_le_two_mul_sq hx
  have hs1 : 43 / 96 * y ^ 2 ≤ s := mul_sq_le_one_sub_cos hy
  have hs2 : s ≤ y ^ 2 / 2 := by have := Real.one_sub_sq_div_two_le_cos (x := y); simp only [s]; linarith
  have hN : ‖exp z - 1‖ ^ 2 = a * (P + 2 * s) := by
    rw [norm_exp_sub_one_sq]; simp only [P, s, a, b, x, y]; linear_combination (-1 : ℝ) * hab
  have hD : ‖exp z + 1‖ ^ 2 = a * (P + 4 - 2 * s) := by
    rw [norm_exp_add_one_sq]; simp only [P, s, a, b, x, y]; linear_combination (-1 : ℝ) * hab
  have hQ : 0 < P + 4 - 2 * s := by nlinarith
  have hX : ‖localCoordAtOne (exp z)‖ ^ 2 = 4 * (P + 2 * s) / (P + 4 - 2 * s) := by
    rw [norm_localCoordAtOne, div_pow, mul_pow, hN, hD]; field_simp; ring
  rw [hX, hr]
  have hP0 : 0 ≤ P := le_trans (by positivity) hP1
  have hs0 : 0 ≤ s := le_trans (by positivity) hs1
  have k1 : (x ^ 2 + y ^ 2) * P ≤ P := by nlinarith
  have k2 : (x ^ 2 + y ^ 2) * s ≤ s := by nlinarith
  constructor
  · rw [le_div_iff₀ hQ]; nlinarith [mul_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y)) hs0]
  · rw [div_le_iff₀ hQ]; nlinarith [mul_nonneg (add_nonneg (sq_nonneg x) (sq_nonneg y)) hP0]

lemma norm_localCoordAtOne_exp_bounds (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖z‖ / 2 ≤ ‖localCoordAtOne (exp z)‖ ∧ ‖localCoordAtOne (exp z)‖ ≤ 3 / 2 * ‖z‖ := by
  obtain ⟨h1, h2⟩ := sq_norm_localCoordAtOne_exp_bounds z hz
  constructor
  · rw [← pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero]; nlinarith
  · rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero]; nlinarith

lemma le_norm_exp_sub_one_of_le_norm (z : ℂ) (hy : |z.im| ≤ π) (hz : 1 / 10 ≤ ‖z‖) : 1 / 21 ≤ ‖exp z - 1‖ := by
  rw [← pow_le_pow_iff_left₀ (by norm_num) (norm_nonneg _) two_ne_zero, norm_exp_sub_one_sq]
  set x := z.re; set y := z.im
  have hr : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
  have hr1 : 1 / 100 ≤ x ^ 2 + y ^ 2 := by rw [← hr]; nlinarith
  have ha : 0 < Real.exp x := Real.exp_pos x
  have hs0 : 0 ≤ 1 - Real.cos y := by linarith [Real.cos_le_one y]
  have hs0' : 0 ≤ 2 * Real.exp x * (1 - Real.cos y) := by positivity
  rcases le_or_gt (1 / 20) |x| with hx | hx
  · have : 1 / 21 ≤ |Real.exp x - 1| := by
      rcases le_abs'.1 hx with h | h
      · have hb := Real.add_one_le_exp (-x)
        have hab : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
        rw [abs_of_neg (by nlinarith)]; nlinarith
      · have := Real.add_one_le_exp x
        rw [abs_of_pos (by linarith)]; linarith
    have : (1 / 21) ^ 2 ≤ (Real.exp x - 1) ^ 2 := by
      rw [← sq_abs (Real.exp x - 1)]; exact pow_le_pow_left₀ (by norm_num) this 2
    linarith
  · have hx2 : x ^ 2 < 1 / 400 := by nlinarith [abs_nonneg x, sq_abs x]
    have hy2 : 3 / 400 ≤ y ^ 2 := by linarith
    have hc := Real.cos_le_one_sub_mul_cos_sq hy
    have hpi : π ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have hs : 3 / 2000 ≤ 1 - Real.cos y := by
      have : 2 / 10 * y ^ 2 ≤ 2 / π ^ 2 * y ^ 2 := by
        gcongr
      linarith
    have hxa : 19 / 20 ≤ Real.exp x := by
      have := Real.add_one_le_exp x; have := (abs_lt.1 hx).1; linarith
    nlinarith [sq_nonneg (Real.exp x - 1), mul_le_mul hxa hs (by norm_num) ha.le]

lemma exists_pos_le_norm_localCoordAtOne_exp : ∃ c > 0, ∀ z : ℂ, |z.im| ≤ π → 1 / 10 ≤ ‖z‖ → exp z ≠ -1 → c ≤ ‖localCoordAtOne (exp z)‖ := by
  refine ⟨2 / 43, by norm_num, fun z hy hz hne => ?_⟩
  have ht := le_norm_exp_sub_one_of_le_norm z hy hz
  have hu : 0 < ‖exp z + 1‖ := norm_pos_iff.2 (fun e => hne (by linear_combination e))
  have hu2 : ‖exp z + 1‖ ≤ ‖exp z - 1‖ + 2 := by
    calc ‖exp z + 1‖ = ‖(exp z - 1) + 2‖ := by ring_nf
      _ ≤ ‖exp z - 1‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ = ‖exp z - 1‖ + 2 := by norm_num
  rw [norm_localCoordAtOne, le_div_iff₀ hu]
  nlinarith

end MonopoleEquations.LocalCoordExpInverse
