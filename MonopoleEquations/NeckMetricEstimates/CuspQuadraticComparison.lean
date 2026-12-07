import MonopoleEquations.NeckMetricEstimates.CuspHeightDerivatives
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.CuspRegionPositivity
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem mul_quadratic_sum_le_of_le (c0 c K0 A B ah eU Qa Y H : ℝ) (hc : 0 ≤ c) (h1 : c * K0 ≤ c0) (hK1 : 1 ≤ K0)
    (hK2 : π * A ^ 2 ≤ K0) (hB : 0 < B) (hah : 0 < ah) (heU : eU ≤ π * A ^ 2 / B ^ 2) (hQ : 0 ≤ Qa)
    (hY : 0 ≤ Y) (hH : c0 / ah ^ 2 * Qa + c0 / B ^ 2 * (2 * Y) ≤ H) : c * (Qa / ah ^ 2 + eU * Y) ≤ H := by
  have hu : 0 ≤ Qa / ah ^ 2 := by positivity
  have hw : 0 ≤ Y / B ^ 2 := by positivity
  have e1 : c0 / ah ^ 2 * Qa = c0 * (Qa / ah ^ 2) := by ring
  have e2 : c0 / B ^ 2 * (2 * Y) = 2 * c0 * (Y / B ^ 2) := by ring
  have h3 : eU * Y ≤ π * A ^ 2 * (Y / B ^ 2) := by
    calc eU * Y ≤ (π * A ^ 2 / B ^ 2) * Y := mul_le_mul_of_nonneg_right heU hY
      _ = _ := by ring
  have hcc : c ≤ c0 := le_trans (by nlinarith) h1
  have hc0 : 0 ≤ c0 := le_trans hc hcc
  have a1 : c * (Qa / ah ^ 2) ≤ c0 * (Qa / ah ^ 2) := mul_le_mul_of_nonneg_right hcc hu
  have a2 : c * (eU * Y) ≤ c * (π * A ^ 2 * (Y / B ^ 2)) := mul_le_mul_of_nonneg_left h3 hc
  have a3 : c * (π * A ^ 2 * (Y / B ^ 2)) ≤ c * (K0 * (Y / B ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK2 hw) hc
  have a4 : c * K0 * (Y / B ^ 2) ≤ c0 * (Y / B ^ 2) := mul_le_mul_of_nonneg_right h1 hw
  have a5 : 0 ≤ c0 * (Y / B ^ 2) := mul_nonneg hc0 hw
  rw [e1, e2] at hH
  nlinarith

theorem mul_comparison_quadratic_le_neck_quadratic (κ C A M B ah m eU v₀ v₁ v₂ v₃ c K0 : ℝ) (hκ : 0 < κ) (hM : 0 < M) (hB : 0 < B)
    (hBM : B ≤ M) (hah : κ * M ≤ ah) (hm : |m| ≤ C * M / B) (heU : eU ≤ π * A ^ 2 / B ^ 2)
    (hK0 : K0 = (2 + 8 * C ^ 2) / κ ^ 2 + π * A ^ 2 + 1) (hc : 0 ≤ c) (hcK : c * K0 ≤ 1) :
    c * (((-v₀ + (1 - 2 * m) * v₂) ^ 2 + (v₁ - (1 - 2 * m) * v₃) ^ 2) / 2 / ah ^ 2 + eU * (v₂ ^ 2 + v₃ ^ 2)) ≤
      (M ^ 2)⁻¹ * ((v₀ ^ 2 + v₁ ^ 2) / 2) + (B ^ 2)⁻¹ * (2 * (v₂ ^ 2 + v₃ ^ 2)) := by
  set X := v₀ ^ 2 + v₁ ^ 2 with hX
  set Y := v₂ ^ 2 + v₃ ^ 2 with hY
  set Qa := ((-v₀ + (1 - 2 * m) * v₂) ^ 2 + (v₁ - (1 - 2 * m) * v₃) ^ 2) / 2 with hQa
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have hQ0 : 0 ≤ Qa := by positivity
  have hpi := Real.pi_pos
  have s1 : Qa ≤ X + (1 - 2 * m) ^ 2 * Y := by
    rw [hQa, hX, hY]
    nlinarith [sq_nonneg (v₀ + (1 - 2 * m) * v₂), sq_nonneg (v₁ + (1 - 2 * m) * v₃)]
  have s2 : (1 - 2 * m) ^ 2 ≤ 2 + 8 * m ^ 2 := by nlinarith [sq_nonneg (1 + 2 * m)]
  have s3 : Qa ≤ X + (2 + 8 * m ^ 2) * Y := le_trans s1 (by nlinarith [mul_le_mul_of_nonneg_right s2 hY0])
  have hkM : 0 < κ * M := by positivity
  have s4 : Qa / ah ^ 2 ≤ Qa / (κ * M) ^ 2 :=
    div_le_div_of_nonneg_left hQ0 (by positivity) (pow_le_pow_left₀ hkM.le hah 2)
  have s5 : Qa / (κ * M) ^ 2 ≤ (X + (2 + 8 * m ^ 2) * Y) / (κ * M) ^ 2 :=
    div_le_div_of_nonneg_right s3 (by positivity)
  have hm2 : m ^ 2 ≤ (C * M / B) ^ 2 := by
    rw [← sq_abs m]; exact pow_le_pow_left₀ (abs_nonneg m) hm 2
  have hdivY : Y / M ^ 2 ≤ Y / B ^ 2 :=
    div_le_div_of_nonneg_left hY0 (by positivity) (pow_le_pow_left₀ hB.le hBM 2)
  have s7 : m ^ 2 * (Y / M ^ 2) ≤ C ^ 2 * (Y / B ^ 2) := by
    calc m ^ 2 * (Y / M ^ 2) ≤ (C * M / B) ^ 2 * (Y / M ^ 2) :=
          mul_le_mul_of_nonneg_right hm2 (by positivity)
      _ = _ := by field_simp
  set ik := 1 / κ ^ 2 with hik
  have hik0 : 0 < ik := by positivity
  have s8 : (X + (2 + 8 * m ^ 2) * Y) / (κ * M) ^ 2 =
      ik * (X / M ^ 2) + 2 * ik * (Y / M ^ 2) + 8 * ik * (m ^ 2 * (Y / M ^ 2)) := by
    rw [hik]; field_simp; ring
  have s9 : eU * Y ≤ π * A ^ 2 * (Y / B ^ 2) := by
    calc eU * Y ≤ (π * A ^ 2 / B ^ 2) * Y := mul_le_mul_of_nonneg_right heU hY0
      _ = _ := by ring
  set xx := X / M ^ 2 with hxx
  set yy := Y / B ^ 2 with hyy
  have hxx0 : 0 ≤ xx := by positivity
  have hyy0 : 0 ≤ yy := by positivity
  have hK : K0 = (2 + 8 * C ^ 2) * ik + π * A ^ 2 + 1 := by rw [hK0, hik]; ring
  have t1 : Qa / ah ^ 2 + eU * Y ≤ ik * xx + ((2 + 8 * C ^ 2) * ik + π * A ^ 2) * yy := by
    have b1 : 2 * ik * (Y / M ^ 2) ≤ 2 * ik * yy := mul_le_mul_of_nonneg_left hdivY (by positivity)
    have b2 : 8 * ik * (m ^ 2 * (Y / M ^ 2)) ≤ 8 * ik * (C ^ 2 * yy) :=
      mul_le_mul_of_nonneg_left s7 (by positivity)
    linarith
  have t2 : ik * xx + ((2 + 8 * C ^ 2) * ik + π * A ^ 2) * yy ≤ K0 * (xx / 2 + yy) := by
    have c1 : 0 ≤ C ^ 2 * ik := by positivity
    have c2 : 0 ≤ π * A ^ 2 := by positivity
    rw [hK]; linarith [mul_nonneg c1 hxx0, mul_nonneg c2 hxx0]
  have t3 : c * (Qa / ah ^ 2 + eU * Y) ≤ c * K0 * (xx / 2 + yy) := by
    have := mul_le_mul_of_nonneg_left (le_trans t1 t2) hc
    linarith
  have hcK_mul : c * K0 * (xx / 2 + yy) ≤ 1 * (xx / 2 + yy) := mul_le_mul_of_nonneg_right hcK (by positivity)
  have e : (M ^ 2)⁻¹ * (X / 2) + (B ^ 2)⁻¹ * (2 * Y) = xx / 2 + 2 * yy := by rw [hxx, hyy]; ring
  rw [e]; linarith

theorem comparison_quadratic_pos_of_ne_zero (ah eU m v₀ v₁ v₂ v₃ : ℝ) (hah : 0 < ah) (heU : 0 < eU)
    (h : ¬(v₀ = 0 ∧ v₁ = 0 ∧ v₂ = 0 ∧ v₃ = 0)) :
    0 < ((-v₀ + (1 - 2 * m) * v₂) ^ 2 + (v₁ - (1 - 2 * m) * v₃) ^ 2) / 2 / ah ^ 2 + eU * (v₂ ^ 2 + v₃ ^ 2) := by
  by_contra hc; push Not at hc
  apply h
  have t1 : 0 ≤ ((-v₀ + (1 - 2 * m) * v₂) ^ 2 + (v₁ - (1 - 2 * m) * v₃) ^ 2) / 2 / ah ^ 2 := by positivity
  have t2 : 0 ≤ eU * (v₂ ^ 2 + v₃ ^ 2) := by positivity
  have z2 : eU * (v₂ ^ 2 + v₃ ^ 2) = 0 := by linarith
  have z1 : ((-v₀ + (1 - 2 * m) * v₂) ^ 2 + (v₁ - (1 - 2 * m) * v₃) ^ 2) / 2 / ah ^ 2 = 0 := by linarith
  have y : v₂ ^ 2 + v₃ ^ 2 = 0 := (mul_eq_zero.mp z2).resolve_left heU.ne'
  have w2 : v₂ = 0 := by nlinarith [sq_nonneg v₂, sq_nonneg v₃]
  have w3 : v₃ = 0 := by nlinarith [sq_nonneg v₂, sq_nonneg v₃]
  rw [w2, w3] at z1
  have q : ((-v₀ + (1 - 2 * m) * 0) ^ 2 + (v₁ - (1 - 2 * m) * 0) ^ 2) / 2 = 0 :=
    (div_eq_zero_iff.mp z1).resolve_right (by positivity)
  have w0 : v₀ = 0 := by nlinarith [sq_nonneg v₀, sq_nonneg v₁]
  have w1 : v₁ = 0 := by nlinarith [sq_nonneg v₀, sq_nonneg v₁]
  exact ⟨w0, w1, w2, w3⟩
end MonopoleEquations.CuspRegionPositivity
