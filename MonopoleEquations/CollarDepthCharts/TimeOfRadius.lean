import MonopoleEquations.CollarDepthCharts.SmoothRampSoftCap
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.SmoothRampCap
open MonopoleEquations.BubbleGluing

theorem timeOfRadius_eq (a : DeformationData) (r : ℝ) : a.timeOfRadius r = a.capRadius + 2 - softCap a.capRadius (ramp (a.capRadius + 5 / 2 - (r - a.radiusOffset) / a.constant)) := rfl

theorem hasDerivAt_timeOfRadius (a : DeformationData) (r : ℝ) : HasDerivAt a.timeOfRadius
    (-((1 - smoothStep (ramp (a.capRadius + 5 / 2 - (r - a.radiusOffset) / a.constant) - (a.capRadius + 6))) *
      (smoothStep (a.capRadius + 5 / 2 - (r - a.radiusOffset) / a.constant) * -(1 / a.constant)))) r := by
  have h1 : HasDerivAt (fun r => a.capRadius + 5 / 2 - (r - a.radiusOffset) / a.constant) (-(1 / a.constant)) r :=
    (((hasDerivAt_id' r).sub_const a.radiusOffset).div_const a.constant).const_sub (a.capRadius + 5 / 2)
  have h2 := (hasDerivAt_ramp _).comp r h1
  have h3 := (hasDerivAt_softCap a.capRadius _).comp r h2
  exact h3.const_sub (a.capRadius + 2)

theorem abs_deriv_timeOfRadius_le (a : DeformationData) (hC : 1 ≤ a.constant) (r : ℝ) : |deriv a.timeOfRadius r| ≤ a.constant⁻¹ := by
  rw [(hasDerivAt_timeOfRadius a r).deriv]
  set A := smoothStep (ramp (a.capRadius + 5 / 2 - (r - a.radiusOffset) / a.constant) - (a.capRadius + 6))
  set B := smoothStep (a.capRadius + 5 / 2 - (r - a.radiusOffset) / a.constant)
  have hA0 : 0 ≤ A := Real.smoothTransition.nonneg _
  have hA1 : A ≤ 1 := Real.smoothTransition.le_one _
  have hB0 : 0 ≤ B := Real.smoothTransition.nonneg _
  have hB1 : B ≤ 1 := Real.smoothTransition.le_one _
  have hCi : 0 ≤ a.constant⁻¹ := inv_nonneg.2 (by linarith)
  have e : -((1 - A) * (B * -(1 / a.constant))) = ((1 - A) * B) * a.constant⁻¹ := by ring
  rw [e, abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) hB0) hCi)]
  exact mul_le_of_le_one_left hCi (mul_le_one₀ (by linarith) hB0 hB1)

theorem contDiff_timeOfRadius (a : DeformationData) : ContDiff ℝ ∞ a.timeOfRadius := by
  have h1 : ContDiff ℝ ∞ (fun r : ℝ => a.capRadius + 5 / 2 - (r - a.radiusOffset) / a.constant) := by fun_prop
  exact contDiff_const.sub ((contDiff_softCap a.capRadius).comp (contDiff_ramp.comp h1))

theorem monotone_timeOfRadius (a : DeformationData) (hC : 1 ≤ a.constant) : Monotone a.timeOfRadius := fun r₁ r₂ h => by
  rw [timeOfRadius_eq, timeOfRadius_eq]
  have h' : a.capRadius + 5 / 2 - (r₂ - a.radiusOffset) / a.constant ≤ a.capRadius + 5 / 2 - (r₁ - a.radiusOffset) / a.constant := by
    have : (r₁ - a.radiusOffset) / a.constant ≤ (r₂ - a.radiusOffset) / a.constant :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    linarith
  have := monotone_softCap a.capRadius (monotone_ramp h')
  linarith

theorem timeOfRadius_radiusOffset (a : DeformationData) (hR : 0 ≤ a.capRadius) : a.timeOfRadius a.radiusOffset = 0 := by
  rw [timeOfRadius_eq, sub_self, zero_div, sub_zero, ramp_of_one_le (by linarith), softCap_eq_self_of_le (by linarith)]; ring

theorem timeOfRadius_radiusOffset_add_two_le (a : DeformationData) (hC : 1 ≤ a.constant) (hR : 0 ≤ a.capRadius) : a.timeOfRadius (a.radiusOffset + 2) ≤ 2 := by
  rw [timeOfRadius_eq]
  have e : a.radiusOffset + 2 - a.radiusOffset = 2 := by ring
  rw [e]
  have h2 : 2 / a.constant ≤ 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hu : a.capRadius ≤ ramp (a.capRadius + 5 / 2 - 2 / a.constant) := by
    have := sub_half_le_ramp (a.capRadius + 5 / 2 - 2 / a.constant); linarith
  have := monotone_softCap a.capRadius hu
  rw [softCap_eq_self_of_le (by linarith)] at this
  linarith

theorem timeOfRadius_eq_of_le_radiusOffset_sub (a : DeformationData) (hC : 1 ≤ a.constant) (hR : 0 ≤ a.capRadius) (r : ℝ) (h : r ≤ a.radiusOffset - 5 * a.constant) : a.timeOfRadius r = -9 / 2 := by
  have hq : (r - a.radiusOffset) / a.constant ≤ -5 := by rw [div_le_iff₀ (by linarith)]; linarith
  rw [timeOfRadius_eq, ramp_of_one_le (by linarith), softCap_eq_of_add_seven_le (by linarith)]; ring

theorem timeOfRadius_eq_of_defaultRadius_sub_le (a : DeformationData) (hC : 1 ≤ a.constant) (hR : 0 ≤ a.capRadius) (r : ℝ) (h : a.defaultRadius - 10 ≤ r) : a.timeOfRadius r = a.capRadius + 2 := by
  unfold DeformationData.defaultRadius at h
  have hq : a.capRadius + 3 ≤ (r - a.radiusOffset) / a.constant := by rw [le_div_iff₀ (by linarith)]; linarith
  rw [timeOfRadius_eq, ramp_of_nonpos (by linarith), softCap_eq_self_of_le (by linarith)]; ring

theorem radiusOffset_sub_le_of_neg_two_le_timeOfRadius (a : DeformationData) (hC : 1 ≤ a.constant) (hR : 0 ≤ a.capRadius) (r : ℝ) (h : -2 ≤ a.timeOfRadius r) : a.radiusOffset - 2 * a.constant ≤ r := by
  by_contra hr
  rw [not_le] at hr
  have hq : (r - a.radiusOffset) / a.constant < -2 := by rw [div_lt_iff₀ (by linarith)]; linarith
  rw [timeOfRadius_eq] at h
  have hv4 : a.capRadius + 4 < ramp (a.capRadius + 5 / 2 - (r - a.radiusOffset) / a.constant) := by
    have := sub_half_le_ramp (a.capRadius + 5 / 2 - (r - a.radiusOffset) / a.constant); linarith
  have : a.capRadius + 4 < softCap a.capRadius (ramp (a.capRadius + 5 / 2 - (r - a.radiusOffset) / a.constant)) := by
    rcases le_total (ramp (a.capRadius + 5 / 2 - (r - a.radiusOffset) / a.constant)) (a.capRadius + 6) with h6 | h6
    · rw [softCap_eq_self_of_le h6]; exact hv4
    · have := monotone_softCap a.capRadius h6; rw [softCap_eq_self_of_le le_rfl] at this; linarith
  linarith

theorem timeOfRadius_spec : ∀ a : DeformationData, 1 ≤ a.constant → 0 ≤ a.capRadius → ContDiff ℝ ∞ a.timeOfRadius ∧ Monotone a.timeOfRadius ∧ a.timeOfRadius a.radiusOffset = 0 ∧
    a.timeOfRadius (a.radiusOffset + 2) ≤ 2 ∧
    ∀ r, |deriv a.timeOfRadius r| ≤ a.constant⁻¹ ∧ -9 / 2 ≤ a.timeOfRadius r ∧ a.timeOfRadius r ≤ a.capRadius + 2 ∧ (r ≤ a.radiusOffset - 5 * a.constant → a.timeOfRadius r = -9 / 2) ∧
      (a.defaultRadius - 10 ≤ r → a.timeOfRadius r = a.capRadius + 2) ∧ (-2 ≤ a.timeOfRadius r → a.radiusOffset - 2 * a.constant ≤ r) := fun a hC hR =>
  ⟨contDiff_timeOfRadius a, monotone_timeOfRadius a hC, timeOfRadius_radiusOffset a hR, timeOfRadius_radiusOffset_add_two_le a hC hR, fun r =>
    ⟨abs_deriv_timeOfRadius_le a hC r, by rw [timeOfRadius_eq]; linarith [softCap_le_add a.capRadius (ramp (a.capRadius + 5 / 2 - (r - a.radiusOffset) / a.constant))],
      by rw [timeOfRadius_eq]; linarith [softCap_nonneg hR (ramp_nonneg (a.capRadius + 5 / 2 - (r - a.radiusOffset) / a.constant))],
      timeOfRadius_eq_of_le_radiusOffset_sub a hC hR r, timeOfRadius_eq_of_defaultRadius_sub_le a hC hR r, radiusOffset_sub_le_of_neg_two_le_timeOfRadius a hC hR r⟩⟩

end MonopoleEquations.SmoothRampCap
