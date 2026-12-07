import MonopoleEquations.WeightedAnalysis.WeightedScaleEstimates
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace PuncturedPlaneRadialProfiles
open WeightedPuncturedPlane

theorem cutoff_nonneg (z : ℂ) : 0 ≤ diskCutoff z := Real.smoothTransition.nonneg _
theorem cutoff_le_one (z : ℂ) : diskCutoff z ≤ 1 := Real.smoothTransition.le_one _
theorem cutoff_eq_one_of_norm_le {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : diskCutoff z = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)
theorem cutoff_eq_zero_of_one_le_norm {z : ℂ} (h : 1 ≤ ‖z‖) : diskCutoff z = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem cutoff_neg (z : ℂ) : diskCutoff (-z) = diskCutoff z := by simp only [diskCutoff, norm_neg]
theorem lengthScale_neg (z : ℂ) : lengthScale (-z) = lengthScale z := by simp only [lengthScale, cutoff_neg, norm_neg]
theorem slowWeight_neg (z : ℂ) : slowWeight (-z) = slowWeight z := by simp only [slowWeight, cutoff_neg, norm_neg]

theorem cutoff_mul_log_norm_nonpos (z : ℂ) : diskCutoff z * Real.log ‖z‖ ≤ 0 := by
  rcases le_or_gt 1 ‖z‖ with h | h
  · simp [cutoff_eq_zero_of_one_le_norm h]
  · exact mul_nonpos_of_nonneg_of_nonpos (cutoff_nonneg z) (Real.log_nonpos (norm_nonneg _) h.le)
theorem log_norm_le_cutoff_mul_log_norm {z : ℂ} (hz : ‖z‖ < 1) : Real.log ‖z‖ ≤ diskCutoff z * Real.log ‖z‖ := by
  have hl : Real.log ‖z‖ ≤ 0 := Real.log_nonpos (norm_nonneg _) hz.le
  nlinarith [cutoff_le_one z, cutoff_nonneg z]
theorem neg_cutoff_mul_log_norm_le_max (z : ℂ) : -(diskCutoff z * Real.log ‖z‖) ≤ max 0 (-Real.log ‖z‖) := by
  rcases le_or_gt 1 ‖z‖ with h | h
  · simp [cutoff_eq_zero_of_one_le_norm h]
  · exact (neg_le_neg (log_norm_le_cutoff_mul_log_norm h)).trans (le_max_right _ _)

theorem lengthScale_pos (z : ℂ) : 0 < lengthScale z := Real.exp_pos _
theorem lengthScale_le_one (z : ℂ) : lengthScale z ≤ 1 := Real.exp_le_one_iff.2 (cutoff_mul_log_norm_nonpos z)
theorem one_le_sqrt_one_add_norm_sq (z : ℂ) : 1 ≤ √(1 + ‖z‖ ^ 2) := by
  rw [Real.one_le_sqrt]; nlinarith [norm_nonneg z]
theorem norm_le_sqrt_one_add_norm_sq (z : ℂ) : ‖z‖ ≤ √(1 + ‖z‖ ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
theorem sqrt_one_add_norm_sq_le_one_add_norm (z : ℂ) : √(1 + ‖z‖ ^ 2) ≤ 1 + ‖z‖ :=
  Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg z]⟩
theorem sqrt_one_add_norm_sq_le_slowWeight (z : ℂ) : √(1 + ‖z‖ ^ 2) ≤ slowWeight z := by unfold slowWeight; linarith [cutoff_mul_log_norm_nonpos z]
theorem one_le_slowWeight (z : ℂ) : 1 ≤ slowWeight z := (one_le_sqrt_one_add_norm_sq z).trans (sqrt_one_add_norm_sq_le_slowWeight z)
theorem slowWeight_pos (z : ℂ) : 0 < slowWeight z := lt_of_lt_of_le one_pos (one_le_slowWeight z)
theorem norm_le_slowWeight (z : ℂ) : ‖z‖ ≤ slowWeight z := (norm_le_sqrt_one_add_norm_sq z).trans (sqrt_one_add_norm_sq_le_slowWeight z)
theorem lengthScale_eq_norm_of_norm_le {z : ℂ} (h : ‖z‖ ≤ 1 / 2) (hz : z ≠ 0) : lengthScale z = ‖z‖ := by
  rw [lengthScale, cutoff_eq_one_of_norm_le h, one_mul, Real.exp_log (norm_pos_iff.2 hz)]
theorem lengthScale_eq_one_of_one_le_norm {z : ℂ} (h : 1 ≤ ‖z‖) : lengthScale z = 1 := by simp [lengthScale, cutoff_eq_zero_of_one_le_norm h]
theorem slowWeight_eq_sqrt_of_one_le_norm {z : ℂ} (h : 1 ≤ ‖z‖) : slowWeight z = √(1 + ‖z‖ ^ 2) := by simp [slowWeight, cutoff_eq_zero_of_one_le_norm h]
theorem slowWeight_eq_sqrt_sub_log_of_norm_le {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : slowWeight z = √(1 + ‖z‖ ^ 2) - Real.log ‖z‖ := by
  simp [slowWeight, cutoff_eq_one_of_norm_le h]
theorem min_norm_one_le_lengthScale_of_ne_zero {z : ℂ} (hz : z ≠ 0) : min ‖z‖ 1 ≤ lengthScale z := by
  rcases le_or_gt 1 ‖z‖ with h | h
  · rw [lengthScale_eq_one_of_one_le_norm h]; exact min_le_right _ _
  · calc min ‖z‖ 1 ≤ ‖z‖ := min_le_left _ _
      _ = Real.exp (Real.log ‖z‖) := (Real.exp_log (norm_pos_iff.2 hz)).symm
      _ ≤ lengthScale z := Real.exp_le_exp.2 (log_norm_le_cutoff_mul_log_norm h)
theorem lengthScale_le_two_mul_norm_of_ne_zero {z : ℂ} (hz : z ≠ 0) : lengthScale z ≤ 2 * ‖z‖ := by
  rcases le_or_gt ‖z‖ (1 / 2) with h | h
  · rw [lengthScale_eq_norm_of_norm_le h hz]; linarith [norm_nonneg z]
  · linarith [lengthScale_le_one z]
theorem lengthScale_le_two_mul_min_norm_one {z : ℂ} (hz : z ≠ 0) : lengthScale z ≤ 2 * min ‖z‖ 1 := by
  rcases le_total ‖z‖ 1 with h | h
  · rw [min_eq_left h]; exact lengthScale_le_two_mul_norm_of_ne_zero hz
  · rw [min_eq_right h]; linarith [lengthScale_le_one z]
theorem slowWeight_le_two_sub_log_norm {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : slowWeight z ≤ 2 - Real.log ‖z‖ := by
  rw [slowWeight_eq_sqrt_sub_log_of_norm_le h]; linarith [sqrt_one_add_norm_sq_le_one_add_norm z]
theorem one_sub_log_norm_le_slowWeight {z : ℂ} (h : ‖z‖ ≤ 1 / 2) : 1 - Real.log ‖z‖ ≤ slowWeight z := by
  rw [slowWeight_eq_sqrt_sub_log_of_norm_le h]; linarith [one_le_sqrt_one_add_norm_sq z]

def normLogWeight (z : ℂ) : ℝ := 1 + ‖z‖ + max 0 (-Real.log ‖z‖)
theorem slowWeight_le_normLogWeight (z : ℂ) : slowWeight z ≤ normLogWeight z := by
  unfold slowWeight normLogWeight; linarith [sqrt_one_add_norm_sq_le_one_add_norm z, neg_cutoff_mul_log_norm_le_max z]
theorem normLogWeight_le_three_mul_slowWeight {z : ℂ} (hz : z ≠ 0) : normLogWeight z ≤ 3 * slowWeight z := by
  have hp := norm_pos_iff.2 hz
  unfold normLogWeight
  rcases le_or_gt ‖z‖ (1 / 2) with h | h
  · have h1 := one_sub_log_norm_le_slowWeight h
    have h2 : 0 ≤ -Real.log ‖z‖ := by
      have := Real.log_nonpos hp.le (by linarith : ‖z‖ ≤ 1); linarith
    rw [max_eq_right h2]; nlinarith
  · rcases le_or_gt 1 ‖z‖ with h' | h'
    · have : max 0 (-Real.log ‖z‖) = 0 := max_eq_left (by linarith [Real.log_nonneg h'])
      rw [this]; linarith [norm_le_slowWeight z, one_le_slowWeight z]
    · have hl : -Real.log ‖z‖ ≤ 1 := by
        have : Real.log (1 / 2) ≤ Real.log ‖z‖ := Real.log_le_log (by norm_num) h.le
        rw [one_div, Real.log_inv] at this
        linarith [Real.log_two_lt_d9]
      have : max 0 (-Real.log ‖z‖) ≤ 1 := max_le (by norm_num) hl
      linarith [one_le_slowWeight z]

theorem min_one_le_mul_min_one {a b c : ℝ} (hab : a ≤ c * b) (hc : 1 ≤ c) : min a 1 ≤ c * min b 1 := by
  rcases le_total b 1 with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans hab
  · rw [min_eq_right h]; linarith [min_le_right a 1]
theorem max_zero_neg_log_le_one_add_max {a b : ℝ} (_ha : 0 < a) (hb : 0 < b) (h : b ≤ 2 * a) :
    max 0 (-Real.log a) ≤ 1 + max 0 (-Real.log b) := by
  refine max_le (by positivity) ?_
  have h1 : Real.log (b / 2) ≤ Real.log a := Real.log_le_log (by positivity) (by linarith)
  rw [Real.log_div hb.ne' (by norm_num)] at h1
  linarith [Real.log_two_lt_d9, le_max_right 0 (-Real.log b)]

theorem mem_puncturedPlane_and_comparable_of_norm_sub_le {z : ℂ} (hz : z ∈ originComplement) (w : ℂ) (h : ‖w - z‖ ≤ lengthScale z / 4) :
    w ∈ originComplement ∧ lengthScale w ≤ 6 * lengthScale z ∧ lengthScale z ≤ 6 * lengthScale w ∧ slowWeight w ≤ 6 * slowWeight z ∧ slowWeight z ≤ 6 * slowWeight w := by
  have hz' : z ≠ 0 := hz
  have hp := norm_pos_iff.2 hz'
  have hr : ‖w - z‖ ≤ ‖z‖ / 2 := by linarith [lengthScale_le_two_mul_norm_of_ne_zero hz']
  have h1 : ‖z‖ / 2 ≤ ‖w‖ := by
    have := norm_sub_le w (w - z); rw [sub_sub_cancel] at this; linarith
  have h2 : ‖w‖ ≤ 3 / 2 * ‖z‖ := by
    have := norm_add_le (w - z) z; rw [sub_add_cancel] at this; linarith
  have hwp : 0 < ‖w‖ := by linarith
  have hw : w ≠ 0 := norm_pos_iff.1 hwp
  refine ⟨hw, ?_, ?_, ?_, ?_⟩
  · have := min_one_le_mul_min_one (b := ‖z‖) h2 (by norm_num)
    have e1 := lengthScale_le_two_mul_min_norm_one hw
    have e2 := min_norm_one_le_lengthScale_of_ne_zero hz'
    linarith [lengthScale_pos z]
  · have := min_one_le_mul_min_one (a := ‖z‖) (b := ‖w‖) (c := 2) (by linarith) (by norm_num)
    have e1 := lengthScale_le_two_mul_min_norm_one hz'
    have e2 := min_norm_one_le_lengthScale_of_ne_zero hw
    linarith [lengthScale_pos w]
  · have := max_zero_neg_log_le_one_add_max hwp hp (by linarith)
    have : normLogWeight w ≤ 2 * normLogWeight z := by unfold normLogWeight; linarith [le_max_left 0 (-Real.log ‖z‖)]
    linarith [slowWeight_le_normLogWeight w, normLogWeight_le_three_mul_slowWeight hz']
  · have := max_zero_neg_log_le_one_add_max hp hwp (by linarith)
    have : normLogWeight z ≤ 2 * normLogWeight w := by unfold normLogWeight; linarith [le_max_left 0 (-Real.log ‖w‖)]
    linarith [slowWeight_le_normLogWeight z, normLogWeight_le_three_mul_slowWeight hw]

end PuncturedPlaneRadialProfiles
end MonopoleEquations
