import MonopoleEquations.TimeFunctionCharts.BubbleGluingConditions
open scoped ContDiff Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TimeFunctionValues
open MonopoleEquations.BubbleGluing

def rampSaturationExp (a : DeformationData) : ℝ := Real.exp (a.constant * (a.capRadius + 7) + 1)

structure NumericalBounds (a : DeformationData) (C₁ : ℝ) : Prop where
  one_le_constant : 1 ≤ a.constant
  capRadius_nonneg : 0 ≤ a.capRadius
  one_le_lengthOffset : 1 ≤ a.lengthOffset
  one_le_boundConstant : 1 ≤ a.boundConstant
  one_le_extraConstant : 1 ≤ C₁
  one_le_depth : 1 ≤ a.depth
  kappa_pos : 0 < a.constantData.kappa
  kappa_le : a.constantData.kappa ≤ 1 / 10 ^ 8
  twelve_le_defaultRadius : 12 ≤ a.defaultRadius
  constant_add_le_radiusOffset : 5 * a.constant + 20 ≤ a.radiusOffset
  thousand_mul_lengthOffset_le_depth : 1000 * a.lengthOffset ≤ a.depth
  mul_depth_rpow_le_kappa_mul : ∀ p q : ℝ, p + 1 / 100 ≤ q →
    (a.lengthOffset + a.boundConstant + C₁ + 1) * (10 ^ 7 * rampSaturationExp a) * a.depth ^ p ≤ a.constantData.kappa * a.depth ^ q

theorem ten_pow_seven_le_exp_twentyNine : (10 : ℝ) ^ 7 ≤ Real.exp 29 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have h : Real.exp 29 = Real.exp 1 ^ 29 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  calc (10 : ℝ) ^ 7 ≤ 2 ^ 29 := by norm_num
    _ ≤ Real.exp 1 ^ 29 := pow_le_pow_left₀ (by norm_num) h2 29

theorem exp_three_le_twentySeven : Real.exp 3 ≤ 27 := by
  have h := Real.exp_one_lt_d9
  have h' : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h']
  calc Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 3
    _ = 27 := by norm_num

theorem numericalBounds_of_largeParameters {a : DeformationData} {C₁ : ℝ} (h : LargeParameters a C₁) : NumericalBounds a C₁ := by
  obtain ⟨ok, hR1, hN, hL, hAL, -, hb⟩ := h
  obtain ⟨hCB, -, hC, hC1, hR, -, -, hA, hk0, hk1⟩ := ok.constant_bounds
  refine ⟨hC, hR, hA, hCB, hC1, hL, hk0, hk1, hN, hR1, hAL, fun p q hpq => le_trans ?_ (hb p q hpq)⟩
  have hLp : 0 ≤ a.depth ^ p := Real.rpow_nonneg (by linarith) p
  refine mul_le_mul_of_nonneg_right ?_ hLp
  unfold DeformationData.dominatingConstant
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have e : a.constant * (a.capRadius + 8) + a.defaultRadius + 30 = 29 + (a.constant * (a.capRadius + 7) + 1) + (a.constant + a.defaultRadius) := by ring
  rw [e, Real.exp_add, Real.exp_add]
  have h1 : 1 ≤ Real.exp (a.constant + a.defaultRadius) := Real.one_le_exp (by linarith)
  have h2 := ten_pow_seven_le_exp_twentyNine
  have h3 : 0 < rampSaturationExp a := Real.exp_pos _
  calc 10 ^ 7 * rampSaturationExp a ≤ Real.exp 29 * rampSaturationExp a := mul_le_mul_of_nonneg_right h2 h3.le
    _ = Real.exp 29 * rampSaturationExp a * 1 := (mul_one _).symm
    _ ≤ Real.exp 29 * rampSaturationExp a * Real.exp (a.constant + a.defaultRadius) :=
      mul_le_mul_of_nonneg_left h1 (mul_pos (Real.exp_pos _) h3).le

namespace NumericalBounds
variable {a : DeformationData} {C₁ : ℝ} (n : NumericalBounds a C₁)
include n

theorem depth_pos : 0 < a.depth := by linarith [n.one_le_depth]
theorem one_le_rampSaturationExp : 1 ≤ rampSaturationExp a := Real.one_le_exp (by nlinarith [n.one_le_constant, n.capRadius_nonneg])
theorem one_le_depth_rpow (p : ℝ) (hp : 0 ≤ p) : 1 ≤ a.depth ^ p := Real.one_le_rpow n.one_le_depth hp
theorem depth_rpow_le_rpow {p q : ℝ} (h : p ≤ q) : a.depth ^ p ≤ a.depth ^ q := Real.rpow_le_rpow_of_exponent_le n.one_le_depth h
theorem depth_rpow_pos (p : ℝ) : 0 < a.depth ^ p := Real.rpow_pos_of_pos n.depth_pos p

theorem mul_depth_rpow_le_kappa_mul_rpow {m : ℝ} (p q : ℝ) (hpq : p + 1 / 100 ≤ q) (hm : m ≤ (a.lengthOffset + a.boundConstant + C₁ + 1) * (10 ^ 7 * rampSaturationExp a)) :
    m * a.depth ^ p ≤ a.constantData.kappa * a.depth ^ q :=
  le_trans (mul_le_mul_of_nonneg_right hm (n.depth_rpow_pos p).le) (n.mul_depth_rpow_le_kappa_mul p q hpq)

theorem kappa_mul_depth_rpow_le (q : ℝ) : a.constantData.kappa * a.depth ^ q ≤ a.depth ^ q / 10 ^ 8 := by
  have := mul_le_mul_of_nonneg_right n.kappa_le (n.depth_rpow_pos q).le
  linarith

theorem depth_rpow_quarter_mul_exp_le_kappa_mul : a.depth ^ (1 / 4 : ℝ) * Real.exp (a.constant * (a.capRadius + 4) + 1 / 2) ≤ a.constantData.kappa * a.depth ^ (1 / 2 : ℝ) := by
  rw [mul_comm]
  refine n.mul_depth_rpow_le_kappa_mul_rpow _ _ (by norm_num) ?_
  have h1 : Real.exp (a.constant * (a.capRadius + 4) + 1 / 2) ≤ rampSaturationExp a :=
    Real.exp_le_exp.2 (by nlinarith [n.one_le_constant, n.capRadius_nonneg])
  nlinarith [n.one_le_rampSaturationExp, n.one_le_lengthOffset, n.one_le_boundConstant, n.one_le_extraConstant]

theorem lengthOffset_add_le_kappa_mul_depth_rpow_half : a.lengthOffset + 2 * a.depth ^ (1 / 16 : ℝ) ≤ a.constantData.kappa * a.depth ^ (1 / 2 : ℝ) := by
  have h := n.mul_depth_rpow_le_kappa_mul_rpow (m := a.lengthOffset + 2) (1 / 16) (1 / 2) (by norm_num) (by nlinarith [n.one_le_rampSaturationExp, n.one_le_lengthOffset, n.one_le_boundConstant, n.one_le_extraConstant])
  nlinarith [n.one_le_depth_rpow (1 / 16) (by norm_num), n.one_le_lengthOffset]

theorem lengthOffset_add_mul_rampSaturationExp_le : (a.lengthOffset + 2 * a.depth ^ (1 / 16 : ℝ)) * rampSaturationExp a ≤ a.depth ^ (1 / 10 : ℝ) := by
  have h := n.mul_depth_rpow_le_kappa_mul_rpow (m := (a.lengthOffset + 2) * rampSaturationExp a) (1 / 16) (1 / 10) (by norm_num)
    (by nlinarith [n.one_le_rampSaturationExp, n.one_le_lengthOffset, n.one_le_boundConstant, n.one_le_extraConstant])
  have h2 := n.kappa_mul_depth_rpow_le (1 / 10)
  have h3 : a.lengthOffset + 2 * a.depth ^ (1 / 16 : ℝ) ≤ (a.lengthOffset + 2) * a.depth ^ (1 / 16 : ℝ) := by
    nlinarith [n.one_le_depth_rpow (1 / 16) (by norm_num), n.one_le_lengthOffset]
  have h4 := mul_le_mul_of_nonneg_right h3 (le_trans zero_le_one n.one_le_rampSaturationExp)
  nlinarith [n.depth_rpow_pos (1 / 10)]

theorem depthThreshold_mul_rampSaturationExp_le : a.depthThreshold * rampSaturationExp a ≤ 2 / 5 * a.depth := by
  have h := n.mul_depth_rpow_le_kappa_mul_rpow (m := a.depthThreshold * rampSaturationExp a) 0 1 (by norm_num)
    (by unfold DeformationData.depthThreshold; nlinarith [n.one_le_rampSaturationExp, n.one_le_lengthOffset, n.one_le_boundConstant, n.one_le_extraConstant])
  have h2 := n.kappa_mul_depth_rpow_le 1
  rw [Real.rpow_zero] at h
  rw [Real.rpow_one] at h h2
  nlinarith [n.depth_pos]

theorem depth_rpow_quarter_mul_rampSaturationExp_le : a.depth ^ (1 / 4 : ℝ) * rampSaturationExp a ≤ a.depth / 10 ^ 6 := by
  have h := n.mul_depth_rpow_le_kappa_mul_rpow (m := 10 ^ 6 * rampSaturationExp a) (1 / 4) 1 (by norm_num)
    (by nlinarith [n.one_le_rampSaturationExp, n.one_le_lengthOffset, n.one_le_boundConstant, n.one_le_extraConstant])
  have h2 := n.kappa_mul_depth_rpow_le 1
  rw [Real.rpow_one] at h h2
  nlinarith [n.depth_pos]

theorem lengthOffset_add_lt_depth_rpow_fifth : a.lengthOffset + a.depth ^ (1 / 16 : ℝ) < a.depth ^ (1 / 5 : ℝ) := by
  have h := n.mul_depth_rpow_le_kappa_mul_rpow (m := a.lengthOffset + 1) (1 / 16) (1 / 5) (by norm_num) (by nlinarith [n.one_le_rampSaturationExp, n.one_le_lengthOffset, n.one_le_boundConstant, n.one_le_extraConstant])
  have h2 := n.kappa_mul_depth_rpow_le (1 / 5)
  nlinarith [n.one_le_depth_rpow (1 / 16) (by norm_num), n.one_le_lengthOffset, n.depth_rpow_pos (1 / 5)]

theorem depth_rpow_fifth_le_kappa_mul_rpow_half : a.depth ^ (1 / 5 : ℝ) ≤ a.constantData.kappa * a.depth ^ (1 / 2 : ℝ) := by
  have h := n.mul_depth_rpow_le_kappa_mul_rpow (m := 1) (1 / 5) (1 / 2) (by norm_num) (by nlinarith [n.one_le_rampSaturationExp, n.one_le_lengthOffset, n.one_le_boundConstant, n.one_le_extraConstant])
  linarith

theorem mul_depth_rpow_fifth_le : (C₁ + 10 ^ 6) * a.depth ^ (1 / 5 : ℝ) ≤ a.depth / 10 ^ 8 := by
  have h := n.mul_depth_rpow_le_kappa_mul_rpow (m := C₁ + 10 ^ 6) (1 / 5) 1 (by norm_num) (by nlinarith [n.one_le_rampSaturationExp, n.one_le_lengthOffset, n.one_le_boundConstant, n.one_le_extraConstant])
  have h2 := n.kappa_mul_depth_rpow_le 1
  rw [Real.rpow_one] at h h2
  linarith

theorem depth_rpow_half_le : a.depth ^ (1 / 2 : ℝ) ≤ a.depth := by
  have := n.depth_rpow_le_rpow (p := 1 / 2) (q := 1) (by norm_num)
  rwa [Real.rpow_one] at this

end NumericalBounds
end MonopoleEquations.TimeFunctionValues
