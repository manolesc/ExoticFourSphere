import MonopoleEquations.QuotientGluingModel.GenericLocusSecondFibration
open scoped ContDiff Topology
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CutoffCoefficientNormBounds

lemma norm_cutoffOneSub_le (B : BasicCutoffProperties) (w : ℂ) : ‖cutoffOneSub w‖ ≤ 1 + ‖w‖ := by
  have ha := B.smoothCutoff_mem_unitInterval (16 / normSq w)
  have hb := B.smoothCutoff_mem_unitInterval (16 * normSq w)
  unfold cutoffOneSub
  calc _ ≤ ‖((1 - smoothCutoff (16 / normSq w) : ℝ) : ℂ)‖ + ‖((1 - smoothCutoff (16 * normSq w) : ℝ) : ℂ) * w‖ :=
        norm_sub_le _ _
    _ ≤ 1 + 1 * ‖w‖ := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg (by linarith)]
        exact add_le_add (by linarith) (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    _ = _ := by ring

lemma norm_horizontalCoefficient_le (B : BasicCutoffProperties) (k : Parameters) (w : ℂ) : ‖MonopoleEquations.BubbleGluing.horizontalCoefficient k w‖ ≤ 1 + 2 * ‖w‖ := by
  have hχ := B.smoothCutoff_mem_unitInterval (normSq (w - 1) / k.cutoffRadius ^ 2)
  have hχ' : 0 ≤ k.cutoffNearOne w ∧ k.cutoffNearOne w ≤ 1 := hχ
  have e : MonopoleEquations.BubbleGluing.horizontalCoefficient k w = ((1 - k.cutoffNearOne w : ℝ) : ℂ) * cutoffOneSub w + (k.cutoffNearOne w : ℂ) * (1 - 2 * w) := by
    simp only [MonopoleEquations.BubbleGluing.horizontalCoefficient]; push_cast; ring
  have h12 : ‖(1 : ℂ) - 2 * w‖ ≤ 1 + 2 * ‖w‖ := by
    have := norm_sub_le (1 : ℂ) (2 * w)
    rw [norm_mul] at this; simpa using this
  have hp := norm_cutoffOneSub_le B w
  rw [e]
  calc _ ≤ ‖((1 - k.cutoffNearOne w : ℝ) : ℂ) * cutoffOneSub w‖ + ‖(k.cutoffNearOne w : ℂ) * (1 - 2 * w)‖ := norm_add_le _ _
    _ ≤ (1 - k.cutoffNearOne w) * (1 + ‖w‖) + k.cutoffNearOne w * (1 + 2 * ‖w‖) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hχ'.1]
        exact add_le_add (mul_le_mul_of_nonneg_left hp (by linarith))
          (mul_le_mul_of_nonneg_left h12 hχ'.1)
    _ ≤ _ := by nlinarith [norm_nonneg w]

lemma norm_mul_cutoffNearOne_sub_le_of_ne_zero (B : BasicCutoffProperties) (k : Parameters) {C : ℝ} (hc : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius ≤ 1 / 4)
    (hlip : ∀ w w', |k.cutoffNearOne w - k.cutoffNearOne w'| ≤ C / k.cutoffRadius * ‖w - w'‖) {w w' : ℂ} (hw : k.cutoffNearOne w ≠ 0) :
    ‖w * (k.cutoffNearOne w : ℂ) - w' * (k.cutoffNearOne w' : ℂ)‖ ≤ (1 + 2 * (C / k.cutoffRadius)) * ‖w - w'‖ := by
  have hw1 : ‖w - 1‖ < 3 / 2 * k.cutoffRadius := by
    by_contra h; push Not at h; exact hw (B.cutoffNearOne_eq_zero k w hc h)
  have hw2 : ‖w‖ ≤ 2 := by
    have := norm_add_le (w - 1) 1
    rw [sub_add_cancel, norm_one] at this; linarith
  have hm : 0 ≤ k.cutoffNearOne w' ∧ k.cutoffNearOne w' ≤ 1 := B.smoothCutoff_mem_unitInterval _
  have e : w * (k.cutoffNearOne w : ℂ) - w' * (k.cutoffNearOne w' : ℂ) =
      w * ((k.cutoffNearOne w - k.cutoffNearOne w' : ℝ) : ℂ) + (w - w') * (k.cutoffNearOne w' : ℂ) := by push_cast; ring
  have hl := hlip w w'
  have hd := norm_nonneg (w - w')
  have hC : 0 ≤ C / k.cutoffRadius * ‖w - w'‖ := le_trans (abs_nonneg _) hl
  rw [e]
  calc _ ≤ ‖w * ((k.cutoffNearOne w - k.cutoffNearOne w' : ℝ) : ℂ)‖ + ‖(w - w') * (k.cutoffNearOne w' : ℂ)‖ := norm_add_le _ _
    _ ≤ 2 * (C / k.cutoffRadius * ‖w - w'‖) + ‖w - w'‖ * 1 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg hm.1]
        exact add_le_add (mul_le_mul hw2 hl (abs_nonneg _) (by norm_num))
          (mul_le_mul_of_nonneg_left hm.2 hd)
    _ = _ := by ring

lemma norm_mul_cutoffNearOne_sub_le (B : BasicCutoffProperties) (k : Parameters) {C : ℝ} (hc : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius ≤ 1 / 4)
    (hlip : ∀ w w', |k.cutoffNearOne w - k.cutoffNearOne w'| ≤ C / k.cutoffRadius * ‖w - w'‖) (w w' : ℂ) :
    ‖w * (k.cutoffNearOne w : ℂ) - w' * (k.cutoffNearOne w' : ℂ)‖ ≤ (1 + 2 * (C / k.cutoffRadius)) * ‖w - w'‖ := by
  by_cases hw : k.cutoffNearOne w ≠ 0
  · exact norm_mul_cutoffNearOne_sub_le_of_ne_zero B k hc hc1 hlip hw
  by_cases hw' : k.cutoffNearOne w' ≠ 0
  · rw [norm_sub_rev, norm_sub_rev w w']; exact norm_mul_cutoffNearOne_sub_le_of_ne_zero B k hc hc1 hlip hw'
  push Not at hw hw'
  rw [hw, hw']; simp only [Complex.ofReal_zero, mul_zero, sub_zero, norm_zero]
  have hC : 0 ≤ C / k.cutoffRadius * ‖w - w'‖ := le_trans (abs_nonneg _) (hlip w w')
  have : 0 ≤ C / k.cutoffRadius := by
    rcases eq_or_lt_of_le (norm_nonneg (w - w')) with h | h
    · have := hlip (w + 1) w
      simp at this
      exact le_trans (abs_nonneg _) (by simpa using this)
    · exact nonneg_of_mul_nonneg_left hC h
  positivity

end MonopoleEquations.CutoffCoefficientNormBounds
