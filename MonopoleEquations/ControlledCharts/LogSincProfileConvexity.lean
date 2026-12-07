import MonopoleEquations.CollarDepthCharts.BubbleGluingConstructions
import MonopoleEquations.NeckMetricEstimates.SincLogProfile
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace LogSincProfileConvexity
open BubbleGluing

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

theorem sinc_pos (x : ℝ) (h0 : -π < x) (h1 : x < π) : 0 < Real.sinc x := by
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · rw [← Real.sinc_neg, Real.sinc_of_ne_zero (by linarith)]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) (by linarith)
  · rw [Real.sinc_zero]; norm_num
  · rw [Real.sinc_of_ne_zero hp.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp h1) hp

theorem deriv_comp_affine (f : ℝ → ℝ) (a b x : ℝ) :
    deriv (fun l => f (a + b * l)) x = b * deriv f (a + b * x) := by
  have h := deriv_comp_mul_left (f := fun u => f (a + u)) (c := b) (x := x)
  simp only [smul_eq_mul] at h
  rw [show (fun l => f (a + b * l)) = (fun l => (fun u => f (a + u)) (b * l)) from rfl, h,
    deriv_comp_const_add]

theorem deriv_comp_affine_add_const (f : ℝ → ℝ) (a b c x : ℝ) :
    deriv (fun l => f (a + b * l) + c) x = b * deriv f (a + b * x) := by
  rw [deriv_add_const, deriv_comp_affine]

theorem deriv_deriv_comp_affine_add_const (f : ℝ → ℝ) (a b c x : ℝ) :
    deriv (deriv (fun l => f (a + b * l) + c)) x = b ^ 2 * deriv (deriv f) (a + b * x) := by
  have h : deriv (fun l => f (a + b * l) + c) = fun y => b * deriv f (a + b * y) :=
    funext fun y => deriv_comp_affine_add_const f a b c y
  rw [h, deriv_const_mul_field, deriv_comp_affine]; ring

theorem deriv_neg_two_mul_log_add_const (A c : ℝ) : deriv (fun l => -2 * Real.log (A + l) + c) = fun y => -2 * (A + y)⁻¹ := by
  funext y
  rw [deriv_add_const, deriv_const_mul_field, deriv_comp_const_add, Real.deriv_log]

theorem deriv_deriv_neg_two_mul_log_add_const (A c x : ℝ) :
    deriv (deriv (fun l => -2 * Real.log (A + l) + c)) x = 2 / (A + x) ^ 2 := by
  rw [deriv_neg_two_mul_log_add_const, deriv_const_mul_field, deriv_comp_const_add (fun u => u⁻¹), deriv_inv]; ring

theorem isSmoothNear_of_isOpen_of_contDiffAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {s : Set E}
    (hs : IsOpen s) (h : ∀ y ∈ s, ContDiffAt ℝ ∞ f y) {y : E} (hy : y ∈ s) : IsSmoothNear f y :=
  Filter.eventually_of_mem (hs.mem_nhds hy) h

theorem logSincProfile_eq_neg_two_mul_log_add {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : logSincProfile y = -2 * Real.log y + regularizedLogSincProfile y := by
  have hp := Real.pi_pos
  have h1' : 0 < 1 - y := by linarith
  have hs : 0 < Real.sin (π * y) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hp h0) (by nlinarith)
  have e1 : Real.sinc (π * (1 - y)) = Real.sin (π * y) / (π * (1 - y)) := by
    rw [Real.sinc_of_ne_zero (mul_pos hp h1').ne', mul_sub, mul_one, Real.sin_pi_sub]
  have e2 : Real.sinc (π * y) = Real.sin (π * y) / (π * y) :=
    Real.sinc_of_ne_zero (mul_pos hp h0).ne'
  unfold logSincProfile regularizedLogSincProfile
  rw [e1, e2, Real.log_div hs.ne' (mul_pos hp h1').ne', Real.log_div hs.ne' (mul_pos hp h0).ne',
    Real.log_mul hp.ne' h1'.ne', Real.log_mul hp.ne' h0.ne']
  ring

theorem regularizedLogSincProfile_eq_logSincProfile_one_sub (y : ℝ) : regularizedLogSincProfile y = logSincProfile (1 - y) + 2 * Real.log (1 - y) := by
  simp only [regularizedLogSincProfile, logSincProfile, sub_sub_cancel]; ring

variable [hK : Fact SincLogProfileProperties]

theorem logSincProfile_eqOn_sincLogProfile : EqOn logSincProfile sincLogProfile (Ioo 0 2) := by
  intro y hy; rw [(Fact.out : SincLogProfileProperties).eq_neg_log_sub_log_sinc y hy.1 hy.2]; rfl

theorem logSincProfile_eventuallyEq_sincLogProfile {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 2) : logSincProfile =ᶠ[𝓝 y] sincLogProfile :=
  Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) logSincProfile_eqOn_sincLogProfile

theorem contDiffAt_logSincProfile {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 2) : ContDiffAt ℝ ∞ logSincProfile y :=
  (((Fact.out : SincLogProfileProperties).contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds hy))).congr_of_eventuallyEq (logSincProfile_eventuallyEq_sincLogProfile hy)

theorem deriv_logSincProfile_eq {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 2) : deriv logSincProfile y = deriv sincLogProfile y := (logSincProfile_eventuallyEq_sincLogProfile hy).deriv_eq

theorem deriv_deriv_logSincProfile_eq {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 2) : deriv (deriv logSincProfile) y = deriv (deriv sincLogProfile) y :=
  (logSincProfile_eventuallyEq_sincLogProfile hy).deriv.deriv_eq

theorem one_div_sq_le_deriv_deriv_logSincProfile {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 2) : 1 / y ^ 2 ≤ deriv (deriv logSincProfile) y := by
  rw [deriv_deriv_logSincProfile_eq hy]; exact (Fact.out : SincLogProfileProperties).inv_sq_le_deriv_deriv y hy.1 hy.2

theorem contDiffAt_regularizedLogSincProfile {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) : ContDiffAt ℝ ∞ regularizedLogSincProfile y := by
  have e : regularizedLogSincProfile = fun y => logSincProfile (1 - y) + 2 * Real.log (1 - y) := funext regularizedLogSincProfile_eq_logSincProfile_one_sub
  rw [e]
  have h1 : 1 - y ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have h2 : (1 : ℝ) - y ≠ 0 := h1.1.ne'
  exact ((contDiffAt_logSincProfile h1).comp y (by fun_prop)).add (contDiffAt_const.mul ((by fun_prop :
    ContDiffAt ℝ ∞ (fun y : ℝ => 1 - y) y).log h2))

end LogSincProfileConvexity
end MonopoleEquations
