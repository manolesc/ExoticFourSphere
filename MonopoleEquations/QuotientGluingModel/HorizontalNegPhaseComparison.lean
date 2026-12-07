import MonopoleEquations.QuotientGluingModel.QuotientModelGluedPairs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HorizontalNegFoldConnectivity
open MonopoleEquations.BubbleGluing

def horizontalFirstCoordCorrection (k : Parameters) (P : ComplexTwoSpace) : ℂ := (k.cutoffNearOne P.2 : ℂ) * horizontalZCoord k P / 2

lemma horizontalTubeChart_fst (k : Parameters) (P : ComplexTwoSpace) : (horizontalTubeChart k P).1 = P.2 * (1 - horizontalFirstCoordCorrection k P) := by
  simp only [horizontalTubeChart, horizontalFirstCoordCorrection]

lemma norm_cutoffOneSub_le_one_add_norm (hB : BasicCutoffProperties) (w : ℂ) : ‖cutoffOneSub w‖ ≤ 1 + ‖w‖ := by
  unfold cutoffOneSub
  have h1 := hB.smoothCutoff_mem_unitInterval (16 / normSq w)
  have h2 := hB.smoothCutoff_mem_unitInterval (16 * normSq w)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  nlinarith [norm_nonneg w]

lemma norm_horizontalFirstCoordCorrection_le (hB : BasicCutoffProperties) (k : Parameters) (hsm : k.IsSmall (1 / 1000)) (P : ComplexTwoSpace) (hP : P ∈ horizontalTubeDomain k) :
    ‖horizontalFirstCoordCorrection k P‖ ≤ 1 / 4 := by
  obtain ⟨hc0, hc1, -, hdel⟩ := hsm
  by_cases hχ : k.cutoffNearOne P.2 = 0
  · simp [horizontalFirstCoordCorrection, hχ]
  have hd : ‖P.2 - 1‖ < 3 / 2 * k.cutoffRadius := by
    by_contra h; exact hχ (hB.cutoffNearOne_eq_zero k P.2 hc0 (not_lt.1 h))
  have hχm : 0 ≤ k.cutoffNearOne P.2 ∧ k.cutoffNearOne P.2 ≤ 1 := hB.smoothCutoff_mem_unitInterval _
  have hv2 : ‖P.2‖ ≤ 2 := by
    have e : P.2 = (P.2 - 1) + 1 := by ring
    have := norm_add_le (P.2 - 1) 1
    rw [← e, norm_one] at this; linarith
  have hc4 : k.cutoffRadius ^ 4 ≤ 1 := pow_le_one₀ hc0.le (by linarith)
  have hn : ‖P.1‖ ≤ 1 / 1000 := by
    have h1 : ‖P.1‖ ≤ ‖P.1‖ * max 1 ‖P.2‖ :=
      le_mul_of_one_le_right (norm_nonneg _) (le_max_left _ _)
    have h2 := hP.2.1
    unfold tubeRadius at h2
    nlinarith
  have hχn : ‖(k.cutoffNearOne P.2 : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hχm.1]; exact hχm.2
  have h1χ : ‖(1 : ℂ) - (k.cutoffNearOne P.2 : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hBH : ‖horizontalCoefficient k P.2‖ ≤ 8 := by
    unfold horizontalCoefficient
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hp := norm_cutoffOneSub_le_one_add_norm hB P.2
    have h12 : ‖(1 : ℂ) - 2 * P.2‖ ≤ 5 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_mul]; norm_num; linarith
    have a1 : ‖(1 : ℂ) - (k.cutoffNearOne P.2 : ℂ)‖ * ‖cutoffOneSub P.2‖ ≤ 1 * 3 :=
      mul_le_mul h1χ (by linarith) (norm_nonneg _) (by norm_num)
    have a2 : ‖(k.cutoffNearOne P.2 : ℂ)‖ * ‖(1 : ℂ) - 2 * P.2‖ ≤ 1 * 5 :=
      mul_le_mul hχn h12 (norm_nonneg _) (by norm_num)
    linarith
  have hden : 1 ≤ ‖2 - P.1 * horizontalCoefficient k P.2‖ := by
    have e : (2 : ℂ) = (2 - P.1 * horizontalCoefficient k P.2) + P.1 * horizontalCoefficient k P.2 := by ring
    have := norm_add_le (2 - P.1 * horizontalCoefficient k P.2) (P.1 * horizontalCoefficient k P.2)
    rw [← e, norm_mul] at this
    have : ‖P.1‖ * ‖horizontalCoefficient k P.2‖ ≤ 1 / 1000 * 8 :=
      mul_le_mul hn hBH (norm_nonneg _) (by norm_num)
    norm_num at *; linarith
  have hz : ‖horizontalZCoord k P‖ ≤ 1 / 100 := by
    unfold horizontalZCoord
    rw [norm_div, div_le_iff₀ (by linarith), norm_mul, norm_mul]
    have : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [this]
    have : ‖P.2‖ * ‖P.1‖ ≤ 2 * (1 / 1000) := mul_le_mul hv2 hn (norm_nonneg _) (by norm_num)
    nlinarith
  unfold horizontalFirstCoordCorrection
  rw [norm_div, norm_mul]
  have : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [this]
  have : ‖(k.cutoffNearOne P.2 : ℂ)‖ * ‖horizontalZCoord k P‖ ≤ 1 * (1 / 100) := mul_le_mul hχn hz (norm_nonneg _) (by norm_num)
  linarith

lemma re_one_sub_div_one_sub_pos (A A' : ℂ) (hA : ‖A‖ ≤ 1 / 4) (hA' : ‖A'‖ ≤ 1 / 4) : 0 < ((1 - A) / (1 - A')).re := by
  have h1 := abs_re_le_norm A
  have h2 := abs_im_le_norm A
  have h3 := abs_re_le_norm A'
  have h4 := abs_im_le_norm A'
  rw [abs_le] at h1 h2 h3 h4
  have hne : (1 : ℂ) - A' ≠ 0 := by
    intro h
    have : A' = 1 := by linear_combination -h
    rw [this, norm_one] at hA'; norm_num at hA'
  rw [Complex.div_re]
  have hns : 0 < normSq (1 - A') := Complex.normSq_pos.2 hne
  simp only [sub_re, one_re, sub_im, one_im]
  rw [← add_div]
  apply div_pos _ hns
  nlinarith

lemma re_inv_rotated_ratio_pos (w : ℂ) (hw : w ≠ 0) (β : ℝ) (A A' : ℂ) (hA : ‖A‖ ≤ 1 / 4) (hA' : ‖A'‖ ≤ 1 / 4) :
    0 < ((-((conj w)⁻¹ * exp (((β : ℝ) : ℂ) * I) * (1 - A'))⁻¹) /
      (-(w * exp (((-β : ℝ) : ℂ) * I) * (1 - A))⁻¹) * exp (((2 * β : ℝ) : ℂ) * I)).re := by
  have hE : exp ((β : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
  have hA1 : (1 : ℂ) - A ≠ 0 := by
    intro h
    have : A = 1 := by linear_combination -h
    rw [this, norm_one] at hA; norm_num at hA
  have hA1' : (1 : ℂ) - A' ≠ 0 := by
    intro h
    have : A' = 1 := by linear_combination -h
    rw [this, norm_one] at hA'; norm_num at hA'
  have hcw : conj w ≠ 0 := by simpa using hw
  have e1 : exp (((-β : ℝ) : ℂ) * I) = (exp ((β : ℂ) * I))⁻¹ := by
    rw [← Complex.exp_neg]; push_cast; ring_nf
  have e2 : exp (((2 * β : ℝ) : ℂ) * I) = exp ((β : ℂ) * I) * exp ((β : ℂ) * I) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  have e : (-((conj w)⁻¹ * exp (((β : ℝ) : ℂ) * I) * (1 - A'))⁻¹) /
      (-(w * exp (((-β : ℝ) : ℂ) * I) * (1 - A))⁻¹) * exp (((2 * β : ℝ) : ℂ) * I) =
      ((normSq w : ℝ) : ℂ) * ((1 - A) / (1 - A')) := by
    rw [e1, e2, ← Complex.mul_conj]
    field_simp
  rw [e, Complex.re_ofReal_mul]
  exact mul_pos (Complex.normSq_pos.2 hw) (re_one_sub_div_one_sub_pos A A' hA hA')

lemma exp_arg_mul_I (z : ℂ) (hz : z ≠ 0) : Complex.exp (arg z * I) = z / (‖z‖ : ℂ) := by
  rw [eq_div_iff (by exact_mod_cast (norm_pos_iff.2 hz).ne'), mul_comm]
  exact norm_mul_exp_arg_mul_I z

lemma phase_eq_exp_arg_div_mul_phase (x x' : ℂ) (hx : x ≠ 0) (hx' : x' ≠ 0) :
    phase x' = Circle.exp (arg (x' / x)) * phase x := by
  apply Circle.ext
  simp only [phase, Circle.coe_mul, Circle.coe_exp]
  rw [exp_arg_mul_I x' hx', exp_arg_mul_I _ (div_ne_zero hx' hx), exp_arg_mul_I x hx, norm_div]
  have h1 : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hx).ne'
  have h2 : (‖x'‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hx').ne'
  push_cast
  field_simp

lemma exp_arg_mul_exp_eq_mul_phase (Q : ℂ) (hQ : Q ≠ 0) (θ : ℝ) :
    Circle.exp (arg (Q * exp ((θ : ℂ) * I))) = Circle.exp θ * phase Q := by
  have hQe : Q * exp ((θ : ℂ) * I) ≠ 0 := mul_ne_zero hQ (Complex.exp_ne_zero _)
  apply Circle.ext
  simp only [phase, Circle.coe_mul, Circle.coe_exp]
  rw [exp_arg_mul_I _ hQe, exp_arg_mul_I _ hQ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  ring

lemma phase_eq_of_rotated_div_mem_slitPlane (x x' : ℂ) (β : ℝ) (hs : x' / x * exp (((2 * β : ℝ) : ℂ) * I) ∈ slitPlane) :
    x ≠ 0 ∧ x' ≠ 0 ∧
    phase x' = Circle.exp (-2 * β + arg (x' / x * exp (((2 * β : ℝ) : ℂ) * I))) * phase x := by
  have hx : x ≠ 0 := fun h => slitPlane_ne_zero hs (by rw [h, div_zero, zero_mul])
  have hx' : x' ≠ 0 := fun h => slitPlane_ne_zero hs (by rw [h, zero_div, zero_mul])
  refine ⟨hx, hx', ?_⟩
  rw [Circle.exp_add, exp_arg_mul_exp_eq_mul_phase _ (div_ne_zero hx' hx), phase_eq_exp_arg_div_mul_phase x x' hx hx', ← mul_assoc,
    ← Circle.exp_add, show -2 * β + 2 * β = 0 by ring, Circle.exp_zero, one_mul]
  rfl

end MonopoleEquations.HorizontalNegFoldConnectivity
