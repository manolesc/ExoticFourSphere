import MonopoleEquations.NeckMetricEstimates.SincLogProfile
open scoped ContDiff Topology Real
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace SincLogProfile

theorem analyticAt_sinc (x : ℝ) : AnalyticAt ℝ Real.sinc x := by
  rw [Real.sinc_eq_dslope]
  rcases eq_or_ne x 0 with rfl | hx
  · obtain ⟨p, hp⟩ := (Real.analyticAt_sin (x := 0))
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  · have h1 : AnalyticAt ℝ (fun y => (Real.sin y - Real.sin 0) / (y - 0)) x :=
      (Real.analyticAt_sin.sub analyticAt_const).div (analyticAt_id.sub analyticAt_const)
        (by simpa using hx)
    refine h1.congr ?_
    filter_upwards [dslope_eventuallyEq_slope_of_ne Real.sin hx] with y hy
    rw [hy, slope_def_field]

theorem contDiff_sinc : ContDiff ℝ ∞ Real.sinc :=
  AnalyticOnNhd.contDiff fun x _ => analyticAt_sinc x

theorem contDiff_sincSum : ContDiff ℝ ∞ sincSum := by
  unfold sincSum
  exact (contDiff_sinc.comp (contDiff_const.mul contDiff_id)).add
    (contDiff_sinc.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem sincSum_one_sub (y : ℝ) : sincSum (1 - y) = sincSum y := by
  unfold sincSum; rw [sub_sub_cancel, add_comm]

theorem sincSum_zero_and_sincSum_one : sincSum 0 = 1 ∧ sincSum 1 = 1 := by
  have hp : Real.sinc π = 0 := by rw [Real.sinc_of_ne_zero Real.pi_ne_zero, Real.sin_pi, zero_div]
  constructor
  · simp [sincSum, hp]
  · simp [sincSum, hp]

theorem sincSum_eq (y : ℝ) (h0 : y ≠ 0) (h1 : y ≠ 1) : sincSum y = Real.sin (π * y) / (π * y * (1 - y)) := by
  have h1' : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hpy : π * y ≠ 0 := mul_ne_zero Real.pi_ne_zero h0
  have hpy' : π * (1 - y) ≠ 0 := mul_ne_zero Real.pi_ne_zero h1'
  unfold sincSum
  rw [Real.sinc_of_ne_zero hpy, Real.sinc_of_ne_zero hpy']
  have hs : Real.sin (π * (1 - y)) = Real.sin (π * y) := by
    rw [mul_sub, mul_one, Real.sin_pi_sub]
  rw [hs]
  field_simp
  ring

theorem sin_pi_mul_neg_of_neg (y : ℝ) (h0 : -1 < y) (h1 : y < 0) : Real.sin (π * y) < 0 := by
  have : 0 < Real.sin (-(π * y)) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [Real.sin_neg] at this; linarith

theorem sin_pi_mul_neg_of_one_lt (y : ℝ) (h0 : 1 < y) (h1 : y < 2) : Real.sin (π * y) < 0 := by
  have : 0 < Real.sin (π * y - π) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [Real.sin_sub_pi] at this; linarith

theorem sin_pi_mul_pos (y : ℝ) (h0 : 0 < y) (h1 : y < 1) : 0 < Real.sin (π * y) :=
  Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

theorem sincSum_pos (y : ℝ) (h0 : -1 < y) (h1 : y < 2) : 0 < sincSum y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [sincSum_zero_and_sincSum_one.1]; norm_num
  rcases eq_or_ne y 1 with rfl | hy1
  · rw [sincSum_zero_and_sincSum_one.2]; norm_num
  rw [sincSum_eq y hy0 hy1]
  have hp := Real.pi_pos
  rcases lt_or_gt_of_ne hy0 with hn | hp0
  · exact div_pos_iff.2 (Or.inr ⟨sin_pi_mul_neg_of_neg y h0 hn,
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp hn) (by linarith)⟩)
  rcases lt_or_gt_of_ne hy1 with hl | hg
  · exact div_pos (sin_pi_mul_pos y hp0 hl) (mul_pos (mul_pos hp hp0) (by linarith))
  · exact div_pos_iff.2 (Or.inr ⟨sin_pi_mul_neg_of_one_lt y hg h1,
      mul_neg_of_pos_of_neg (mul_pos hp hp0) (by linarith)⟩)

theorem sinc_pos (x : ℝ) (h0 : -π < x) (h1 : x < π) : 0 < Real.sinc x := by
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · rw [← Real.sinc_neg, Real.sinc_of_ne_zero (by linarith)]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) (by linarith)
  · rw [Real.sinc_zero]; norm_num
  · rw [Real.sinc_of_ne_zero hp.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp h1) hp

theorem sincSum_eq_sinc_div (y : ℝ) (h0 : y ≠ 0) : sincSum y = Real.sinc (π * (1 - y)) / y := by
  rcases eq_or_ne y 1 with rfl | h1
  · rw [sincSum_zero_and_sincSum_one.2]; simp
  have h1' : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hs : Real.sin (π * (1 - y)) = Real.sin (π * y) := by
    rw [mul_sub, mul_one, Real.sin_pi_sub]
  rw [sincSum_eq y h0 h1, Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero h1'), hs]
  have := Real.pi_ne_zero
  field_simp

theorem sincLogProfile_eq (y : ℝ) (h0 : 0 < y) (h1 : y < 2) :
    sincLogProfile y = -Real.log y - Real.log (Real.sinc (π * (1 - y))) := by
  have hs : 0 < Real.sinc (π * (1 - y)) :=
    sinc_pos _ (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  unfold sincLogProfile
  rw [sincSum_eq_sinc_div y h0.ne', Real.log_div hs.ne' h0.ne']
  ring

theorem contDiffOn_sincLogProfile : ContDiffOn ℝ ∞ sincLogProfile (Ioo 0 2) := by
  unfold sincLogProfile
  refine (contDiffOn_const.mul (Real.contDiffOn_log.mono ?_)).sub
    (contDiff_sincSum.contDiffOn.log fun y hy => (sincSum_pos y (by linarith [hy.1]) hy.2).ne')
  intro y hy; exact ne_of_gt hy.1

theorem sincLogProfile_one : sincLogProfile 1 = 0 := by simp [sincLogProfile, sincSum_zero_and_sincSum_one.2]

theorem sincLogProfile_add_one_sub (y : ℝ) (h0 : 0 < y) (h1 : y < 1) :
    sincLogProfile y + sincLogProfile (1 - y) = -2 * Real.log (Real.sin (π * y) / π) := by
  have hm := sincSum_eq y h0.ne' h1.ne
  have hmp := sincSum_pos y (by linarith) (by linarith)
  have h1' : 0 < 1 - y := by linarith
  have : Real.sin (π * y) / π = y * (1 - y) * sincSum y := by
    rw [hm]; have := Real.pi_ne_zero; field_simp
  rw [this, Real.log_mul (by positivity) hmp.ne', Real.log_mul h0.ne' h1'.ne']
  unfold sincLogProfile; rw [sincSum_one_sub]; ring

theorem exists_bounds_sincSum : ∃ c > 0, ∀ y ∈ Icc (-1 / 2 : ℝ) (3 / 2), c ≤ sincSum y ∧ sincSum y ≤ 2 := by
  obtain ⟨x, hx, hmin⟩ := (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 3 / 2)).exists_isMinOn
    (nonempty_Icc.2 (by norm_num)) contDiff_sincSum.continuous.continuousOn
  refine ⟨sincSum x, sincSum_pos x (by linarith [hx.1]) (by linarith [hx.2]), fun y hy => ⟨hmin hy, ?_⟩⟩
  unfold sincSum; linarith [Real.sinc_le_one (π * y), Real.sinc_le_one (π * (1 - y))]

end SincLogProfile
end MonopoleEquations
