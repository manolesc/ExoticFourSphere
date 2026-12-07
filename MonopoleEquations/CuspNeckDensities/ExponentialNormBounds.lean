import MonopoleEquations.CuspNeckDensities.CoordinateChangeSmoothness
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.PotentialSmoothness
noncomputable section
namespace MonopoleEquations.PeriodicInitialDensity

lemma one_div_fifteen_le_norm_exp_sub_one {V : ℂ} (hV : 1 / 4 ≤ ‖V‖) (him : |V.im| ≤ 4) : 1 / 15 ≤ ‖exp V - 1‖ := by
  set x := V.re with hxd
  set y := V.im with hyd
  have hre : (exp V - 1).re = Real.exp x * Real.cos y - 1 := by simp [Complex.exp_re, x, y]
  have him' : (exp V - 1).im = Real.exp x * Real.sin y := by simp [Complex.exp_im, x, y]
  have nre := Complex.abs_re_le_norm (exp V - 1)
  have nim := Complex.abs_im_le_norm (exp V - 1)
  have hnorm : ‖exp V‖ = Real.exp x := Complex.norm_exp V
  by_cases hx : 1 / 8 ≤ |x|
  · have h1 : |‖exp V‖ - 1| ≤ ‖exp V - 1‖ := by simpa using abs_norm_sub_norm_le (exp V) 1
    rw [hnorm] at h1
    rcases le_abs'.1 hx with h | h
    · have : Real.exp x ≤ 8 / 9 := by
        have e := Real.add_one_le_exp (-x)
        have : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos x, Real.exp_pos (-x)]
      have := neg_abs_le (Real.exp x - 1); linarith
    · have := Real.add_one_le_exp x
      have := le_abs_self (Real.exp x - 1); linarith
  · push_neg at hx
    have hx' := abs_lt.1 hx
    have hex : 7 / 8 ≤ Real.exp x := by
      have e := Real.add_one_le_exp x; linarith
    by_cases hy : π / 2 ≤ |y|
    · have hc : Real.cos y ≤ 0 := by
        rw [← Real.cos_abs]
        apply Real.cos_nonpos_of_pi_div_two_le_of_le hy
        linarith [Real.pi_gt_three]
      have : Real.exp x * Real.cos y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos x).le hc
      have := neg_le_abs (Real.exp x * Real.cos y - 1)
      rw [hre] at nre; linarith
    · push_neg at hy
      have hy0 : 1 / 8 ≤ |y| := by
        have := Complex.norm_le_abs_re_add_abs_im V
        linarith
      have hj : 2 / π * |y| ≤ Real.sin |y| := Real.mul_le_sin (abs_nonneg y) hy.le
      have hsabs : Real.sin |y| ≤ |Real.sin y| := by
        rcases le_or_gt 0 y with h | h
        · rw [abs_of_nonneg h]; exact le_abs_self _
        · rw [abs_of_neg h, Real.sin_neg]; exact neg_le_abs _
      have hpi := Real.pi_lt_d2
      have hπ : 0 < π := Real.pi_pos
      have h2 : 2 / π * (1 / 8) ≤ 2 / π * |y| := mul_le_mul_of_nonneg_left hy0 (by positivity)
      have h3 : 1 / 13 ≤ 2 / π * (1 / 8) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hπ]; linarith
      have h4 : |(exp V - 1).im| = Real.exp x * |Real.sin y| := by
        rw [him', abs_mul, abs_of_pos (Real.exp_pos x)]
      have : 7 / 8 * (1 / 13) ≤ Real.exp x * |Real.sin y| :=
        mul_le_mul hex (by linarith) (by norm_num) (Real.exp_pos x).le
      linarith

lemma exp_ne_one_and_norm_localCoordAtOne_exp_ge {V : ℂ} (hV : 1 / 4 ≤ ‖V‖) (him : |V.im| ≤ 4) :
    exp V ≠ 1 ∧ (exp V + 1 = 0 ∨ Real.exp (-|V.re|) / 15 ≤ ‖localCoordAtOne (exp V)‖) := by
  have h := one_div_fifteen_le_norm_exp_sub_one hV him
  refine ⟨fun h' => by rw [h', sub_self, norm_zero] at h; linarith, ?_⟩
  by_cases h0 : exp V + 1 = 0
  · exact Or.inl h0
  right
  have hp : 0 < ‖exp V + 1‖ := norm_pos_iff.2 h0
  have e1 : ‖exp V + 1‖ ≤ 2 * Real.exp |V.re| := by
    have := norm_add_le (exp V) 1
    rw [Complex.norm_exp] at this; simp at this
    have := Real.exp_le_exp.2 (le_abs_self V.re)
    have := Real.one_le_exp (abs_nonneg V.re)
    linarith
  have e2 : Real.exp (-|V.re|) * Real.exp |V.re| = 1 := by rw [← Real.exp_add]; simp
  rw [localCoordAtOne, norm_div, norm_mul, le_div_iff₀ hp]
  simp only [Complex.norm_ofNat]
  have hE := Real.exp_pos (-|V.re|)
  nlinarith [mul_le_mul_of_nonneg_left e1 hE.le]

lemma smoothRamp_le_abs {a s : ℝ} (ha : 0 ≤ a) : smoothRamp a s ≤ |s| := by
  by_cases hs : s ≤ a
  · rw [smoothRamp_of_le hs]; exact abs_nonneg s
  · have h1 := Real.smoothTransition.le_one (s - a)
    have h2 := Real.smoothTransition.nonneg (s - a)
    simp only [smoothRamp]; rw [abs_of_pos (by linarith)]; nlinarith

lemma cuspDepth_nonneg {c : ConstantChoice} (hc : AdmissibleConstants c) (l : ℝ) (W : ℂ) : 0 ≤ cuspDepth c l W := by
  unfold cuspDepth; split_ifs
  · rw [triangularEndDepthSum_horizontalNeg]; exact add_nonneg (neighbourDepth_nonneg hc _ _ _) (neighbourDepth_nonneg hc _ _ _)
  · exact le_rfl

lemma eq_zero_of_norm_sub_latticePoint_lt_one {l : ℝ} (hl : 8 ≤ l) {z : ℂ} (hre : |z.re| < l / 2 + 1) (him : |z.im| < π + 1) {j k : ℤ}
    (h : ‖z - rectangularLatticePoint l j k‖ < 1) : j = 0 ∧ k = 0 := by
  have h1 := lt_of_le_of_lt (Complex.abs_re_le_norm _) h
  have h2 := lt_of_le_of_lt (Complex.abs_im_le_norm _) h
  simp only [Complex.sub_re, Complex.sub_im, latticePoint_re, latticePoint_im] at h1 h2
  constructor
  · by_contra hj
    have : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    have e : |(j : ℝ)| * l = |(j : ℝ) * l| := by rw [abs_mul, abs_of_pos (by linarith : (0:ℝ) < l)]
    have := abs_sub_abs_le_abs_sub ((j : ℝ) * l) z.re
    rw [abs_sub_comm] at h1
    nlinarith
  · by_contra hk
    have : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    have e : |(2 * π * k : ℝ)| = 2 * π * |(k : ℝ)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)]
    have := abs_sub_abs_le_abs_sub (2 * π * k) z.im
    rw [abs_sub_comm] at h2
    nlinarith [Real.pi_gt_three]

end MonopoleEquations.PeriodicInitialDensity
