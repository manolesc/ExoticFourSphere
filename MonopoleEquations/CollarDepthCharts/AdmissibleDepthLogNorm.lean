import MonopoleEquations.CollarDepthCharts.HoldsForAdmissibleData
import MonopoleEquations.ControlledCharts.TubeAndCornerChartProperties
open scoped ContDiff Topology Real ComplexConjugate
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LogConformalDepthChart
open MonopoleEquations.BubbleGluing

theorem logNorm_exp (z : ℂ) : logNorm (Complex.exp z) = z.re := by
  simp [logNorm, Complex.norm_exp]

theorem ofReal_exp_neg_logNorm_mul_inv (P : ℂ) : ((Real.exp (-logNorm P) : ℝ) : ℂ) * (unitVector P)⁻¹ = P⁻¹ := by
  by_cases h : P = 0
  · simp [h, unitVector]
  · have hn : (‖P‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr h
    have hp : 0 < ‖P‖ := norm_pos_iff.mpr h
    simp only [unitVector, logNorm, Real.exp_neg, Real.exp_log hp]
    push_cast
    field_simp
    exact div_self (by exact_mod_cast hn)

theorem exp_logNorm_mul_unit (P : ℂ) : ((Real.exp (logNorm P) : ℝ) : ℂ) * unitVector P = P := by
  by_cases h : P = 0
  · simp [h, unitVector]
  · have hn : (‖P‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
    have hp : 0 < ‖P‖ := norm_pos_iff.mpr h
    simp only [unitVector, logNorm, Real.exp_log hp]
    field_simp

theorem abs_smoothRamp_sub_le (a a' b : ℝ) : |smoothRamp a b - smoothRamp a' b| ≤ |a| + |a'| + 1 := by
  unfold smoothRamp
  have h0 := Real.smoothTransition.nonneg (b - a)
  have h1 := Real.smoothTransition.le_one (b - a)
  have h2 := Real.smoothTransition.nonneg (b - a')
  have h3 := Real.smoothTransition.le_one (b - a')
  by_cases hb : |b| ≤ |a| + |a'| + 1
  · rw [← mul_sub, abs_mul]
    have : |smoothStep (b - a) - smoothStep (b - a')| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    calc |b| * |smoothStep (b - a) - smoothStep (b - a')| ≤ |b| * 1 := by gcongr
      _ ≤ _ := by linarith
  · push Not at hb
    rcases le_or_gt 0 b with hb0 | hb0
    · rw [abs_of_nonneg hb0] at hb
      have e1 : smoothStep (b - a) = 1 := Real.smoothTransition.one_of_one_le (by linarith [le_abs_self a, abs_nonneg a'])
      have e2 : smoothStep (b - a') = 1 := Real.smoothTransition.one_of_one_le (by linarith [le_abs_self a', abs_nonneg a])
      rw [e1, e2]; simp; positivity
    · rw [abs_of_neg hb0] at hb
      have e1 : smoothStep (b - a) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [neg_abs_le a, abs_nonneg a'])
      have e2 : smoothStep (b - a') = 0 := Real.smoothTransition.zero_of_nonpos (by linarith [neg_abs_le a', abs_nonneg a])
      rw [e1, e2]; simp; positivity

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  ext <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  ext i; fin_cases i <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

def IsAdmissibleDepth (c : ConstantChoice) (κ CB L : ℝ) : Prop := 1 ≤ L ∧ (0 < κ → 1 ≤ κ * √L ∧ c.lengthOffset + 2 * sixteenthRoot L < κ * L) ∧
  2 * sixteenthRoot L ≤ L / 10 ^ 7 ∧ c.lengthOffset + 2 * sixteenthRoot L ≤ L ^ (1 / 5 : ℝ) ∧ CB ≤ 2 / 5 * L ∧ 3 * errorZoneDepth L < sixteenthRoot L ∧
  c.initialDepth + 1 + (|depthThreshold c.parameters| + |c.initialDepth| + 1) < sixteenthRoot L ∧ 0 < sixteenthRoot L

theorem eventually_le_rpow_atTop (a C : ℝ) (ha : 0 < a) : ∀ᶠ L : ℝ in atTop, C ≤ L ^ a :=
  (tendsto_rpow_atTop ha).eventually_ge_atTop C

theorem eventually_isAdmissibleDepth (c : ConstantChoice) (κ CB : ℝ) : ∀ᶠ L in atTop, IsAdmissibleDepth c κ CB L := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (5 / 2 * CB),
    eventually_le_rpow_atTop (15 / 16) ((|c.lengthOffset| + 3) / κ) (by norm_num), eventually_le_rpow_atTop (1 / 2) (1 / κ) (by norm_num),
    eventually_le_rpow_atTop (15 / 16) (2 * 10 ^ 7) (by norm_num), eventually_le_rpow_atTop (11 / 80) (|c.lengthOffset| + 2) (by norm_num),
    eventually_le_rpow_atTop (1 / 48) 4 (by norm_num), eventually_le_rpow_atTop (1 / 16) (c.initialDepth + 1 + (|depthThreshold c.parameters| + |c.initialDepth| + 1) + 1) (by norm_num)]
    with L h1 hCB hA hk h7 h5 h48 hs
  have hL : 0 < L := by linarith
  have hm1 : 1 ≤ L ^ (1 / 16 : ℝ) := Real.one_le_rpow h1 (by norm_num)
  have eL : L = L ^ (1 / 16 : ℝ) * L ^ (15 / 16 : ℝ) := by
    rw [← Real.rpow_add hL]; norm_num
  have e5 : L ^ (1 / 5 : ℝ) = L ^ (1 / 16 : ℝ) * L ^ (11 / 80 : ℝ) := by
    rw [← Real.rpow_add hL]; norm_num
  have e16 : L ^ (1 / 16 : ℝ) = L ^ (1 / 24 : ℝ) * L ^ (1 / 48 : ℝ) := by
    rw [← Real.rpow_add hL]; norm_num
  have hb1 : 0 < L ^ (1 / 24 : ℝ) := Real.rpow_pos_of_pos hL _
  have aA := le_abs_self c.lengthOffset
  refine ⟨h1, fun hκ => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.sqrt_eq_rpow]
    have := mul_le_mul_of_nonneg_left hk hκ.le
    rwa [mul_one_div_cancel hκ.ne'] at this
  · have h := mul_le_mul_of_nonneg_left hA hκ.le
    rw [mul_div_cancel₀ _ hκ.ne'] at h
    unfold sixteenthRoot
    calc c.lengthOffset + 2 * L ^ (1 / 16 : ℝ) < (|c.lengthOffset| + 3) * L ^ (1 / 16 : ℝ) := by
          nlinarith [mul_nonneg (abs_nonneg c.lengthOffset) (sub_nonneg.2 hm1)]
      _ ≤ κ * L ^ (15 / 16 : ℝ) * L ^ (1 / 16 : ℝ) := by gcongr
      _ = κ * (L ^ (1 / 16 : ℝ) * L ^ (15 / 16 : ℝ)) := by ring
      _ = κ * L := by rw [← eL]
  · unfold sixteenthRoot
    have : 2 * 10 ^ 7 * L ^ (1 / 16 : ℝ) ≤ L := by
      calc _ ≤ L ^ (15 / 16 : ℝ) * L ^ (1 / 16 : ℝ) := by gcongr
        _ = L ^ (1 / 16 : ℝ) * L ^ (15 / 16 : ℝ) := by ring
        _ = L := eL.symm
    linarith
  · unfold sixteenthRoot; rw [e5]
    nlinarith [mul_nonneg (abs_nonneg c.lengthOffset) (sub_nonneg.2 hm1),
      mul_le_mul_of_nonneg_left h5 (by linarith : (0 : ℝ) ≤ L ^ (1 / 16 : ℝ))]
  · linarith
  · unfold sixteenthRoot errorZoneDepth; rw [e16]; nlinarith
  · unfold sixteenthRoot; linarith
  · unfold sixteenthRoot; linarith

end MonopoleEquations.LogConformalDepthChart
