import Mathlib
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations.SystemConcatenation

def timeReparamOntoReal (s : ℝ) : ℝ := Real.smoothTransition (4 * s) + Real.smoothTransition (-s) * (s * Real.sin s)

def timeReparamLateRise (s : ℝ) : ℝ := Real.smoothTransition (4 * s - 3)

theorem contDiff_timeReparamOntoReal : ContDiff ℝ ∞ timeReparamOntoReal := by
  unfold timeReparamOntoReal
  have h1 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  fun_prop

theorem contDiff_timeReparamLateRise : ContDiff ℝ ∞ timeReparamLateRise := by
  unfold timeReparamLateRise
  have h1 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  fun_prop

theorem continuous_timeReparamOntoReal : Continuous timeReparamOntoReal := contDiff_timeReparamOntoReal.continuous
theorem continuous_timeReparamLateRise : Continuous timeReparamLateRise := contDiff_timeReparamLateRise.continuous

theorem timeReparamOntoReal_zero : timeReparamOntoReal 0 = 0 := by simp [timeReparamOntoReal, Real.smoothTransition.zero]

theorem timeReparamOntoReal_of_nonneg {s : ℝ} (h : 0 ≤ s) : timeReparamOntoReal s = Real.smoothTransition (4 * s) := by
  simp [timeReparamOntoReal, Real.smoothTransition.zero_of_nonpos (by linarith : -s ≤ 0)]

theorem timeReparamOntoReal_eq_one {s : ℝ} (h : 1/4 ≤ s) : timeReparamOntoReal s = 1 := by
  rw [timeReparamOntoReal_of_nonneg (by linarith)]; exact Real.smoothTransition.one_of_one_le (by linarith)

theorem timeReparamOntoReal_mem_Icc {s : ℝ} (h : 0 ≤ s) : timeReparamOntoReal s ∈ Icc (0:ℝ) 1 := by
  rw [timeReparamOntoReal_of_nonneg h]; exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem timeReparamOntoReal_of_le_neg_one {s : ℝ} (h : s ≤ -1) : timeReparamOntoReal s = s * Real.sin s := by
  simp [timeReparamOntoReal, Real.smoothTransition.zero_of_nonpos (by linarith : 4 * s ≤ 0),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ -s)]

theorem exists_le_half_timeReparamOntoReal_eq (y : ℝ) : ∃ s ≤ 1/2, timeReparamOntoReal s = y := by
  obtain ⟨k, hk⟩ := exists_nat_gt (|y|)
  set a : ℝ := -((2 * k + 1/2) * Real.pi) with ha
  set b : ℝ := -((2 * k + 3/2) * Real.pi) with hb
  have hpi := Real.pi_gt_three
  have hk0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hab : b ≤ a := by rw [ha, hb]; nlinarith
  have ha1 : a ≤ -1 := by rw [ha]; nlinarith
  have hsa : Real.sin a = -1 := by
    rw [ha, Real.sin_neg]
    have : (2 * (k:ℝ) + 1/2) * Real.pi = Real.pi / 2 + (k:ℤ) * (2 * Real.pi) := by push_cast; ring
    rw [this, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
  have hsb : Real.sin b = 1 := by
    rw [hb, Real.sin_neg]
    have : (2 * (k:ℝ) + 3/2) * Real.pi = 3 * Real.pi / 2 + (k:ℤ) * (2 * Real.pi) := by push_cast; ring
    rw [this, Real.sin_add_int_mul_two_pi]
    have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_two]; norm_num
  have hva : timeReparamOntoReal a = (2 * k + 1/2) * Real.pi := by rw [timeReparamOntoReal_of_le_neg_one ha1, hsa, ha]; ring
  have hvb : timeReparamOntoReal b = -((2 * k + 3/2) * Real.pi) := by rw [timeReparamOntoReal_of_le_neg_one (by linarith), hsb, hb]; ring
  have hy1 : y ≤ timeReparamOntoReal a := by rw [hva]; have := le_abs_self y; nlinarith
  have hy2 : timeReparamOntoReal b ≤ y := by rw [hvb]; have := neg_abs_le y; nlinarith
  have hmem : y ∈ Icc (timeReparamOntoReal b) (timeReparamOntoReal a) := ⟨hy2, hy1⟩
  obtain ⟨s, hs, hsy⟩ := intermediate_value_Icc hab continuous_timeReparamOntoReal.continuousOn hmem
  exact ⟨s, by linarith [hs.2], hsy⟩

theorem timeReparamLateRise_eq_zero_of_le {s : ℝ} (h : s ≤ 3/4) : timeReparamLateRise s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem timeReparamLateRise_one : timeReparamLateRise 1 = 1 := by
  unfold timeReparamLateRise; norm_num [Real.smoothTransition.one]

theorem timeReparamLateRise_mem_Icc (s : ℝ) : timeReparamLateRise s ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

end MonopoleEquations.SystemConcatenation
