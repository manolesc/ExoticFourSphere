import MonopoleEquations.NeckMetricEstimates.UniformDerivBoundsCalculus
open scoped ContDiff Topology Real
open Set Filter Metric
noncomputable section
namespace MonopoleEquations
namespace ProfileJetBounds
open BubbleGluing

theorem bounds_of_numericalHypotheses {K : BubblingData} (h : K.NumericalHypotheses) : 1 ≤ K.constants.lengthOffset ∧ 0 < K.kappa ∧ K.kappa ≤ 1 / 10 ^ 6 ∧ 0 < √K.gluing.depth ∧
    10 ^ 8 ≤ √K.gluing.depth ∧ 10 ^ 16 ≤ K.gluing.depth ∧ 8 ≤ Real.log K.gluing.depth ∧ 100 * K.constants.lengthOffset ≤ K.kappa * √K.gluing.depth := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hs0 : 0 ≤ √K.gluing.depth := Real.sqrt_nonneg _
  have hs : 10 ^ 8 ≤ √K.gluing.depth := by nlinarith [mul_nonneg (sub_nonneg.2 h3) hs0]
  have hL0 : 0 ≤ K.gluing.depth := by
    by_contra hn; push_neg at hn
    have := Real.sqrt_eq_zero'.2 hn.le; linarith
  have hL : 10 ^ 16 ≤ K.gluing.depth := by
    have := Real.sq_sqrt hL0; nlinarith
  have hlog : 8 ≤ Real.log K.gluing.depth := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have e : Real.exp 8 = Real.exp 1 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
    have h3' : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    calc Real.exp 8 = Real.exp 1 ^ 8 := e
      _ ≤ 3 ^ 8 := by gcongr
      _ ≤ K.gluing.depth := by linarith
  exact ⟨h1, h2, h3, by linarith, hs, hL, hlog, h4⟩

theorem fullWidth_pos {K : BubblingData} (h : K.NumericalHypotheses) : 0 < K.fullWidth := by
  obtain ⟨h1, -, -, -, -, hL, -⟩ := bounds_of_numericalHypotheses h
  unfold BubblingData.fullWidth; linarith

def profileBoundExponent (K : BubblingData) (p b : ℝ) : ℝ :=
  K.widthExponent p * smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2))

theorem widthOfDepth_eq_fullWidth_mul_exp (K : BubblingData) (p b : ℝ) : K.widthOfDepth p b = K.fullWidth * Real.exp (profileBoundExponent K p b) := rfl

theorem profileBoundExponent_nonneg_and_le {K : BubblingData} (h : K.NumericalHypotheses) (p b : ℝ) : 0 ≤ profileBoundExponent K p b ∧ profileBoundExponent K p b ≤ 3 * Real.log K.gluing.depth := by
  obtain ⟨-, -, -, -, -, -, hl, -⟩ := bounds_of_numericalHypotheses h
  unfold profileBoundExponent BubblingData.widthExponent
  have a1 := Real.smoothTransition.nonneg p
  have a2 := Real.smoothTransition.le_one p
  have b1 := Real.smoothTransition.nonneg (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2))
  have b2 := Real.smoothTransition.le_one (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2))
  constructor
  · have : 0 ≤ 3 * Real.log K.gluing.depth := by linarith
    positivity
  · have h0 : 0 ≤ 3 * Real.log K.gluing.depth := by linarith
    calc 3 * Real.log K.gluing.depth * smoothStep p * smoothStep _ ≤ 3 * Real.log K.gluing.depth * 1 * 1 := by gcongr
      _ = _ := by ring

theorem widthOfDepth_pos {K : BubblingData} (h : K.NumericalHypotheses) (p b : ℝ) : 0 < K.widthOfDepth p b := by
  rw [widthOfDepth_eq_fullWidth_mul_exp]; exact mul_pos (fullWidth_pos h) (Real.exp_pos _)

theorem fullWidth_le_widthOfDepth {K : BubblingData} (h : K.NumericalHypotheses) (p b : ℝ) : K.fullWidth ≤ K.widthOfDepth p b := by
  rw [widthOfDepth_eq_fullWidth_mul_exp]
  have := Real.one_le_exp (profileBoundExponent_nonneg_and_le h p b).1
  nlinarith [fullWidth_pos h]

theorem widthOfDepth_le_fullWidth_mul_depth_pow {K : BubblingData} (h : K.NumericalHypotheses) (p b : ℝ) : K.widthOfDepth p b ≤ K.fullWidth * K.gluing.depth ^ 3 := by
  rw [widthOfDepth_eq_fullWidth_mul_exp]
  obtain ⟨-, -, -, -, -, hL, -⟩ := bounds_of_numericalHypotheses h
  have e : Real.exp (3 * Real.log K.gluing.depth) = K.gluing.depth ^ 3 := by
    rw [show (3 : ℝ) * Real.log K.gluing.depth = ((3 : ℕ) : ℝ) * Real.log K.gluing.depth by norm_num, Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have := Real.exp_le_exp.2 (profileBoundExponent_nonneg_and_le h p b).2
  rw [e] at this
  exact mul_le_mul_of_nonneg_left this (fullWidth_pos h).le

theorem log_widthOfDepth {K : BubblingData} (h : K.NumericalHypotheses) (p b : ℝ) : Real.log (K.widthOfDepth p b) = Real.log K.fullWidth + profileBoundExponent K p b := by
  rw [widthOfDepth_eq_fullWidth_mul_exp, Real.log_mul (fullWidth_pos h).ne' (Real.exp_pos _).ne', Real.log_exp]

theorem widthOfDepth_eq_fullWidth_of_nonpos (K : BubblingData) {p : ℝ} (hp : p ≤ 0) (b : ℝ) : K.widthOfDepth p b = K.fullWidth := by
  have h0 : smoothStep p = 0 := Real.smoothTransition.zero_of_nonpos hp
  rw [widthOfDepth_eq_fullWidth_mul_exp, profileBoundExponent, BubblingData.widthExponent, h0]; simp

theorem smoothStep_logRatio_eq_zero_of_large {K : BubblingData} (h : K.NumericalHypotheses) {b : ℝ} (hb : 0 < K.constants.lengthOffset + b) (hf : K.kappa * K.gluing.depth ≤ K.constants.lengthOffset + b) :
    smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2)) = 0 := by
  obtain ⟨-, hk, -, -, -, hL, hl, -⟩ := bounds_of_numericalHypotheses h
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (by linarith)
  apply Real.log_nonpos (by positivity)
  rw [div_le_one hb]; exact hf

theorem smoothStep_logRatio_eq_one_of_small {K : BubblingData} (h : K.NumericalHypotheses) {b : ℝ} (hb : 0 < K.constants.lengthOffset + b) (hn : K.constants.lengthOffset + b ≤ K.kappa * √K.gluing.depth) :
    smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + b)) / (Real.log K.gluing.depth / 2)) = 1 := by
  obtain ⟨-, hk, -, hs, -, hL, hl, -⟩ := bounds_of_numericalHypotheses h
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by linarith), one_mul]
  have e : Real.log K.gluing.depth / 2 = Real.log √K.gluing.depth := by rw [Real.log_sqrt (by linarith)]
  rw [e]
  apply Real.log_le_log hs
  have hLs : √K.gluing.depth * √K.gluing.depth = K.gluing.depth := Real.mul_self_sqrt (by linarith)
  rw [le_div_iff₀ hb]
  calc √K.gluing.depth * (K.constants.lengthOffset + b) ≤ √K.gluing.depth * (K.kappa * √K.gluing.depth) := by gcongr
    _ = K.kappa * (√K.gluing.depth * √K.gluing.depth) := by ring
    _ = K.kappa * K.gluing.depth := by rw [hLs]

theorem widthOfDepth_eq_of_large_or_small {K : BubblingData} (h : K.NumericalHypotheses) (p b : ℝ) (hb : 0 ≤ b) :
    (p ≤ 0 ∨ K.kappa * K.gluing.depth ≤ K.constants.lengthOffset + b → K.widthOfDepth p b = K.fullWidth) ∧
    (K.constants.lengthOffset + b ≤ K.kappa * √K.gluing.depth → K.widthOfDepth p b = K.widthOfDepth p 0) := by
  obtain ⟨hA, hk, -, hs, -, hL, hl, hlarge⟩ := bounds_of_numericalHypotheses h
  have hb0 : 0 < K.constants.lengthOffset + b := by linarith
  constructor
  · rintro (hp | hf)
    · exact widthOfDepth_eq_fullWidth_of_nonpos K hp b
    · rw [widthOfDepth_eq_fullWidth_mul_exp, profileBoundExponent, smoothStep_logRatio_eq_zero_of_large h hb0 hf]; simp
  · intro hn
    rw [widthOfDepth_eq_fullWidth_mul_exp, widthOfDepth_eq_fullWidth_mul_exp, profileBoundExponent, profileBoundExponent, smoothStep_logRatio_eq_one_of_small h hb0 hn, smoothStep_logRatio_eq_one_of_small h (by linarith) (by linarith)]

end ProfileJetBounds
end MonopoleEquations
