import MonopoleEquations.CuspNeckDensities.ShallowCuspMaxDensityPositivity
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DensityPositivity
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

theorem round_eq_of_abs_sub_lt {r : ℝ} {j : ℤ} (h : |r - j| < 1 / 2) : round r = j := by
  rw [round_eq, Int.floor_eq_iff]
  have := abs_lt.1 h
  constructor <;> linarith

theorem angularTwist_add_two_pi_mul_int (tw : TwistFunctions) (θ : ℝ) (k : ℤ) : tw.angularTwist (θ + 2 * π * k) = tw.angularTwist θ + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := tw.angularTwist_add_two_pi (θ + 2 * π * n)
    push_cast at ih ⊢
    rw [show θ + 2 * π * (n + 1) = θ + 2 * π * n + 2 * π by ring, this, ih]; ring
  | pred n ih =>
    have := tw.angularTwist_add_two_pi (θ + 2 * π * (-(n : ℝ) - 1))
    push_cast at ih ⊢
    rw [show θ + 2 * π * (-(n : ℝ) - 1) + 2 * π = θ + 2 * π * (-(n : ℝ)) by ring, ih] at this
    linarith

theorem smoothRamp_le_max {a s : ℝ} (ha : 0 ≤ a) : smoothRamp a s ≤ max s 0 := by
  rcases le_or_gt s a with h | h
  · rw [smoothRamp_eq_zero_of_le h]; exact le_max_right _ _
  · unfold smoothRamp
    have := Real.smoothTransition.le_one (s - a)
    have := Real.smoothTransition.nonneg (s - a)
    have hs : 0 < s := by linarith
    calc s * smoothStep (s - a) ≤ s * 1 := by gcongr
      _ ≤ max s 0 := by rw [mul_one]; exact le_max_left _ _

theorem triangularEndDepthSum_horizontalNeg_conj_le (c : ConstantChoice) (hs1 : 0 ≤ c.initialDepth) (v : ℂ) : c.triangularEndDepthSum .horizontalNeg (conj v) ≤ |2 * logNorm v| := by
  rw [triangularEndDepthSum_horizontalNeg, logNorm_conj]
  rcases le_or_gt 0 (logNorm v) with h | h
  · rw [smoothRamp_eq_zero_of_le (by linarith : -2 * logNorm v ≤ c.initialDepth), abs_of_nonneg (by linarith)]
    have := smoothRamp_le_max (s := 2 * logNorm v) hs1
    rw [max_eq_left (by linarith)] at this; linarith
  · rw [smoothRamp_eq_zero_of_le (by linarith : 2 * logNorm v ≤ c.initialDepth), abs_of_neg (by linarith)]
    have := smoothRamp_le_max (s := -2 * logNorm v) hs1
    rw [max_eq_left (by linarith)] at this; linarith

theorem PositivityHypotheses.exp_neg_two_mul_baseModulus_le (H : PositivityHypotheses P) : Real.exp (-(2 * P.baseModulus)) ≤ 1 / 1000 := by
  have : Real.exp (-(2 * P.baseModulus)) ≤ Real.exp (-7) := Real.exp_le_exp.2 (by linarith [H.le_baseModulus])
  have h2 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
  have := Real.exp_one_gt_d9
  have h3 : (2.7 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith) 7
  have h4 : (1000 : ℝ) ≤ Real.exp 7 := by rw [h2]; norm_num at h3 ⊢; linarith
  have h7 : Real.exp (-7) ≤ 1 / 1000 := by
    rw [Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  linarith

theorem latticeReduce_re_im (l : ℝ) (x : ℂ) : (latticeReduce l x).re = x.re - realLatticeIndex l x * l ∧
    (latticeReduce l x).im = x.im - 2 * π * imagLatticeIndex x := by
  refine ⟨?_, ?_⟩ <;> simp [latticeReduce, rectangularLatticePoint] <;> ring

theorem PositivityHypotheses.latticeIndex_eq_of_near_reduced (H : PositivityHypotheses P) {x : ℂ} (hr : ‖latticeReduce P.baseModulus x‖ ≤ 1 / 100) {y : ℂ} (hy : ‖y - x‖ < 1 / 10) :
    realLatticeIndex P.baseModulus y = realLatticeIndex P.baseModulus x ∧ imagLatticeIndex y = imagLatticeIndex x := by
  obtain ⟨h1, h2⟩ := latticeReduce_re_im P.baseModulus x
  have a1 := (Complex.abs_re_le_norm (latticeReduce P.baseModulus x)).trans hr
  have a2 := (Complex.abs_im_le_norm (latticeReduce P.baseModulus x)).trans hr
  have b1 := (Complex.abs_re_le_norm (y - x)).trans hy.le
  have b2 := (Complex.abs_im_le_norm (y - x)).trans hy.le
  rw [h1] at a1; rw [h2] at a2
  simp only [sub_re, sub_im] at b1 b2
  have hl := H.le_baseModulus
  constructor
  · unfold realLatticeIndex
    apply round_eq_of_abs_sub_lt
    have : y.re / P.baseModulus - (round (x.re / P.baseModulus) : ℤ) = (y.re - (realLatticeIndex P.baseModulus x : ℝ) * P.baseModulus) / P.baseModulus := by
      unfold realLatticeIndex; field_simp
    rw [this, abs_div, abs_of_pos (show (0:ℝ) < P.baseModulus by linarith), div_lt_iff₀ (show (0:ℝ) < P.baseModulus by linarith)]
    have := abs_sub_le (y.re - (realLatticeIndex P.baseModulus x : ℝ) * P.baseModulus) (x.re - (realLatticeIndex P.baseModulus x : ℝ) * P.baseModulus) 0
    simp only [sub_zero] at this
    have e : y.re - ↑(realLatticeIndex P.baseModulus x) * P.baseModulus - (x.re - ↑(realLatticeIndex P.baseModulus x) * P.baseModulus) = y.re - x.re := by ring
    rw [e] at this
    linarith
  · unfold imagLatticeIndex
    apply round_eq_of_abs_sub_lt
    have hpi := Real.pi_gt_three
    have : y.im / (2 * π) - (round (x.im / (2 * π)) : ℤ) = (y.im - 2 * π * (imagLatticeIndex x : ℝ)) / (2 * π) := by
      unfold imagLatticeIndex; field_simp
    rw [this, abs_div, abs_of_pos (show (0:ℝ) < 2 * π by positivity), div_lt_iff₀ (show (0:ℝ) < 2 * π by positivity)]
    have := abs_sub_le (y.im - 2 * π * (imagLatticeIndex x : ℝ)) (x.im - 2 * π * (imagLatticeIndex x : ℝ)) 0
    simp only [sub_zero] at this
    have e : y.im - 2 * π * ↑(imagLatticeIndex x) - (x.im - 2 * π * ↑(imagLatticeIndex x)) = y.im - x.im := by ring
    rw [e] at this
    linarith

end MonopoleEquations.DensityPositivity
