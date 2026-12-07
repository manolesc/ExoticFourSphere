import MonopoleEquations.NeckMetricEstimates.CuspRegionComplexCoordinates
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.CuspRegionPositivity
open MonopoleEquations MonopoleEquations.BubbleGluing

theorem contDiffAt_sinc_of_ne_zero (x : ℝ) (hx : x ≠ 0) : ContDiffAt ℝ ∞ Real.sinc x := by
  have h : Real.sinc =ᶠ[𝓝 x] fun y => Real.sin y / y := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact Real.sinc_of_ne_zero hy
  exact (Real.contDiff_sin.contDiffAt.div contDiffAt_id hx).congr_of_eventuallyEq h

theorem sinc_pos_of_lt_pi (x : ℝ) (h0 : 0 < x) (h1 : x < π) : 0 < Real.sinc x := by
  rw [Real.sinc_of_ne_zero h0.ne']
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi h0 h1) h0

theorem two_div_pi_le_sinc (x : ℝ) (h0 : 0 < x) (h1 : x ≤ π / 2) : 2 / π ≤ Real.sinc x := by
  rw [Real.sinc_of_ne_zero h0.ne', le_div_iff₀ h0]
  exact Real.mul_le_sin h0.le h1

theorem contDiffAt_regularizedLogSincProfile (y : ℝ) (h0 : 0 < y) (h1 : y < 1) : ContDiffAt ℝ ∞ regularizedLogSincProfile y := by
  have hs : ContDiffAt ℝ ∞ (fun y : ℝ => Real.sinc (π * y)) y :=
    (contDiffAt_sinc_of_ne_zero (π * y) (by positivity)).comp y (contDiffAt_const.mul contDiffAt_id)
  have hp : 0 < Real.sinc (π * y) := sinc_pos_of_lt_pi _ (by positivity) (by nlinarith [Real.pi_pos])
  show ContDiffAt ℝ ∞ (fun y : ℝ => Real.log (1 - y) - Real.log (Real.sinc (π * y))) y
  exact ((contDiffAt_const.sub contDiffAt_id).log (by simp; linarith)).sub (hs.log hp.ne')

theorem contDiffAt_selfInteractionTerm (A t l : ℝ) (hA : 0 < A) (ht : 0 < t) (hl : 0 < A + l) (h1 : t * (A + l) < 1) :
    ContDiffAt ℝ ∞ (selfInteractionTerm A t) l := by
  have h2 : ContDiffAt ℝ ∞ (fun l : ℝ => regularizedLogSincProfile (t * (A + l))) l :=
    (contDiffAt_regularizedLogSincProfile _ (by positivity) h1).comp l (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id))
  have h3 : ContDiffAt ℝ ∞ (fun l : ℝ => Real.log ((A + l) / A)) l :=
    ((contDiffAt_const.add contDiffAt_id).div contDiffAt_const hA.ne').log
      (by simp only [id]; exact (div_pos hl hA).ne')
  show ContDiffAt ℝ ∞ (fun l : ℝ => -2 * Real.log ((A + l) / A) + regularizedLogSincProfile (t * (A + l)) - regularizedLogSincProfile (t * A)) l
  exact ((contDiffAt_const.mul h3).add h2).sub contDiffAt_const

theorem isSmoothNear_selfInteractionTerm (A t l : ℝ) (hA : 0 < A) (ht : 0 < t) (hl : 0 < A + l) (h1 : t * (A + l) < 1) :
    IsSmoothNear (selfInteractionTerm A t) l := by
  have ho : IsOpen {l : ℝ | 0 < A + l ∧ t * (A + l) < 1} :=
    (isOpen_lt continuous_const (continuous_const.add continuous_id)).inter
      (isOpen_lt (continuous_const.mul (continuous_const.add continuous_id)) continuous_const)
  filter_upwards [ho.mem_nhds ⟨hl, h1⟩] with l' hl'
  exact contDiffAt_selfInteractionTerm A t l' hA ht hl'.1 hl'.2

theorem selfInteractionTerm_le_log (A t l : ℝ) (hA : 0 < A) (ht : 0 < t) (hl : 0 < A + l) (h1 : t * (A + l) ≤ 1 / 2)
    (h0 : t * A ≤ 1 / 2) : selfInteractionTerm A t l ≤ Real.log (π * A ^ 2 / (A + l) ^ 2) := by
  have y1 : 0 < t * (A + l) := by positivity
  have y0 : 0 < t * A := by positivity
  have hpi := Real.pi_pos
  have s1 : 2 / π ≤ Real.sinc (π * (t * (A + l))) := two_div_pi_le_sinc _ (by positivity) (by nlinarith)
  have s0p : 0 < Real.sinc (π * (t * A)) := sinc_pos_of_lt_pi _ (by positivity) (by nlinarith)
  have s0 : Real.sinc (π * (t * A)) ≤ 1 := Real.sinc_le_one _
  have r1 : regularizedLogSincProfile (t * (A + l)) ≤ Real.log π - Real.log 2 := by
    have a : Real.log (1 - t * (A + l)) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have b : Real.log (2 / π) ≤ Real.log (Real.sinc (π * (t * (A + l)))) :=
      Real.log_le_log (by positivity) s1
    rw [Real.log_div (by norm_num) hpi.ne'] at b
    unfold regularizedLogSincProfile; linarith
  have r0 : -Real.log 2 ≤ regularizedLogSincProfile (t * A) := by
    have a : Real.log (1 / 2) ≤ Real.log (1 - t * A) := Real.log_le_log (by norm_num) (by linarith)
    have b : Real.log (Real.sinc (π * (t * A))) ≤ 0 := Real.log_nonpos s0p.le s0
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at a
    unfold regularizedLogSincProfile; linarith
  have e1 : Real.log ((A + l) / A) = Real.log (A + l) - Real.log A := Real.log_div hl.ne' hA.ne'
  have e2 : Real.log (π * A ^ 2 / (A + l) ^ 2) =
      Real.log π + 2 * Real.log A - 2 * Real.log (A + l) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hpi.ne' (by positivity),
      Real.log_pow, Real.log_pow]; push_cast; ring
  rw [e2]; unfold selfInteractionTerm; rw [e1]; linarith

theorem exp_selfInteractionTerm_le (A t l : ℝ) (hA : 0 < A) (ht : 0 < t) (hl : 0 < A + l) (h1 : t * (A + l) ≤ 1 / 2)
    (h0 : t * A ≤ 1 / 2) : Real.exp (selfInteractionTerm A t l) ≤ π * A ^ 2 / (A + l) ^ 2 := by
  have := Real.exp_le_exp.mpr (selfInteractionTerm_le_log A t l hA ht hl h1 h0)
  rwa [Real.exp_log (by have := Real.pi_pos; positivity)] at this

end MonopoleEquations.CuspRegionPositivity
