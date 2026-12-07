import MonopoleEquations.ControlledCharts.PotentialUpperBoundProfileEstimates
open scoped Topology Real
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace PotentialUpperBound
open BubbleGluing

structure EndConstantConditions (c : ConstantChoice) (D : TubeFace) : Prop where
  three_le_initialDepth : 3 ≤ c.initialDepth
  initialDepth_add_one_le_terminalDepth : c.initialDepth + 1 ≤ c.terminalDepth
  one_le_lengthOffset : 1 ≤ c.lengthOffset
  depthThreshold_le_initialDepth : BubbleGluing.depthThreshold c.parameters ≤ c.initialDepth
  endDepth_le_two_of_depthThreshold_le : ∀ w : ℂ, ∀ j j', j ≠ j' → BubbleGluing.depthThreshold c.parameters ≤ endDepth D j w → endDepth D j' w ≤ 2

theorem basePotential_zero_eq_of_le_endDepth {c : ConstantChoice} {D : TubeFace} (h : EndConstantConditions c D) (j : Fin 3) (w : ℂ) (hb : c.terminalDepth + 1 ≤ endDepth D j w) :
    c.basePotential 0 D w = 2 * logNorm (deriv (endCoordinate D j) w / endCoordinate D j w) - 2 * Real.log ((c.lengthOffset + endDepth D j w) / c.lengthOffset) := by
  have hA : 0 < c.lengthOffset := by linarith [h.one_le_lengthOffset]
  have hlbj : c.neighbourDepth D j w = endDepth D j w := by
    simp only [ConstantChoice.neighbourDepth, smoothRamp, smoothStep]; rw [Real.smoothTransition.one_of_one_le (by linarith [h.initialDepth_add_one_le_terminalDepth]), mul_one]
  have hlbi : ∀ i, i ≠ j → c.neighbourDepth D i w = 0 := fun i hi => by
    have := h.endDepth_le_two_of_depthThreshold_le w j i (Ne.symm hi) (by linarith [h.initialDepth_add_one_le_terminalDepth, h.depthThreshold_le_initialDepth])
    simp only [ConstantChoice.neighbourDepth, smoothRamp, smoothStep]; rw [Real.smoothTransition.zero_of_nonpos (by linarith [h.three_le_initialDepth]), mul_zero]
  have hFF : ∀ l, farInteractionTerm c.lengthOffset 0 l = 0 := fun l => by simp [farInteractionTerm]
  have hGG : ∀ l, selfInteractionTerm c.lengthOffset 0 l = -2 * Real.log ((c.lengthOffset + l) / c.lengthOffset) := fun l => by simp [selfInteractionTerm]
  have hs : Real.smoothTransition (0 - c.terminalDepth) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith [h.three_le_initialDepth, h.initialDepth_add_one_le_terminalDepth])
  simp only [ConstantChoice.basePotential, hFF, hGG, ite_self, add_zero, smoothStep]
  rw [Finset.sum_eq_single j (fun i _ hi => by rw [hlbi i hi, hs]; simp [div_self hA.ne']) (by simp), hlbj,
    Real.smoothTransition.one_of_one_le (by linarith)]
  simp only [pantsEndLogDensity]; ring

theorem exp_two_logNorm_sub_log_le (x bd A K : ℝ) (r : ℂ) (hx : 0 < x) (hr0 : r ≠ 0) (hr : ‖r‖ ≤ K / x) (hA : 0 < A)
    (hlog : Real.log x ≠ 0) (hbd : |Real.log x| / 2 ≤ bd) :
    Real.exp (2 * logNorm r - 2 * Real.log ((A + bd) / A)) ≤ 4 * K ^ 2 * A ^ 2 * (1 / (x ^ 2 * Real.log x ^ 2)) := by
  have hL : 0 < |Real.log x| := abs_pos.2 hlog
  have hbd0 : 0 < bd := by linarith
  have hn : 0 < ‖r‖ := norm_pos_iff.2 hr0
  have hAb : A + bd ≠ 0 := by linarith
  have e1 : Real.exp (2 * logNorm r - 2 * Real.log ((A + bd) / A)) = ‖r‖ ^ 2 * (A / (A + bd)) ^ 2 := by
    rw [Real.exp_sub, logNorm, show (2:ℝ) * Real.log ‖r‖ = Real.log (‖r‖ ^ 2) by rw [Real.log_pow]; norm_num,
      show (2:ℝ) * Real.log ((A + bd) / A) = Real.log (((A + bd) / A) ^ 2) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity), Real.exp_log (by positivity)]
    field_simp
  rw [e1]
  have h1 : ‖r‖ ^ 2 ≤ (K / x) ^ 2 := pow_le_pow_left₀ hn.le hr 2
  have h2 : A / (A + bd) ≤ 2 * A / |Real.log x| := by
    rw [div_le_div_iff₀ (by linarith) hL]; nlinarith [mul_le_mul_of_nonneg_left hbd hA.le]
  have h2' : (A / (A + bd)) ^ 2 ≤ (2 * A / |Real.log x|) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  calc ‖r‖ ^ 2 * (A / (A + bd)) ^ 2 ≤ (K / x) ^ 2 * (2 * A / |Real.log x|) ^ 2 :=
        mul_le_mul h1 h2' (by positivity) (by positivity)
    _ = 4 * K ^ 2 * A ^ 2 * (1 / (x ^ 2 * Real.log x ^ 2)) := by
        rw [div_pow, div_pow, sq_abs]; field_simp; ring

theorem exp_neg_two_mul_add_two_le_one_third (T : ℝ) (hT : 0 ≤ T) : Real.exp (-(2 * T + 2)) ≤ 1 / 3 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num; linarith [Real.add_one_le_exp (2 * T + 2)]

theorem three_le_exp_two_mul_add_two (T : ℝ) (hT : 0 ≤ T) : 3 ≤ Real.exp (2 * T + 2) := by
  linarith [Real.add_one_le_exp (2 * T + 2)]

theorem complex_norm_two : ‖(2 : ℂ)‖ = 2 := by norm_num

end PotentialUpperBound
end MonopoleEquations
