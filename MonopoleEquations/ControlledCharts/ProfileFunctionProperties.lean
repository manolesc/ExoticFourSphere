import MonopoleEquations.ControlledCharts.InteractionTermConvexity
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace LogSincProfileConvexity
open BubbleGluing

theorem isOpen_setOf_pos_and_abs_lt_one_and_abs_lt_one {f g h : ℝ × ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    IsOpen {x | 0 < f x ∧ |g x| < 1 ∧ |h x| < 1} :=
  (isOpen_lt continuous_const hf).inter
    ((isOpen_lt hg.abs continuous_const).inter (isOpen_lt hh.abs continuous_const))

variable [hK : Fact SincLogProfileProperties]

theorem exists_abs_le_of_mul_le_nine_div_ten : ∃ C : ℝ, ∀ A t l : ℝ, 0 < A → 0 ≤ t → 0 < A + l → t * (A + l) ≤ 9 / 10 →
    |deriv (selfInteractionTerm A t) l| ≤ C / (A + l) ∧ |deriv (farInteractionTerm A t) l| ≤ C * t := by
  obtain ⟨C, hC⟩ := (Fact.out : SincLogProfileProperties).exists_abs_deriv_le_deriv_deriv_le
  have hC0 : C ≤ 2 + 10 * |C| := by linarith [le_abs_self C, abs_nonneg C]
  refine ⟨2 + 10 * |C|, fun A t l hA ht hAl htl => ⟨?_, ?_⟩⟩
  · rcases ht.eq_or_lt with rfl | ht'
    · rw [(selfInteractionTerm_zero_eventuallyEq hA hAl).deriv_eq, deriv_neg_two_mul_log_add_const]
      have e : |(-2 : ℝ) * (A + l)⁻¹| = 2 / (A + l) := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hAl)]; norm_num; ring
      rw [e]; exact div_le_div_of_nonneg_right (by linarith [abs_nonneg C]) hAl.le
    · rw [(selfInteractionTerm_eventuallyEq_of_pos hA ht' hAl (by linarith)).deriv_eq, deriv_comp_affine_add_const]
      have hx : t * A + t * l = t * (A + l) := by ring
      have hxp : 0 < t * (A + l) := mul_pos ht' hAl
      have hk := (hC (t * A + t * l) (by rw [hx]; exact hxp) (by rw [hx]; linarith)).1
      rw [deriv_logSincProfile_eq ⟨by rw [hx]; exact hxp, by rw [hx]; linarith⟩, abs_mul, abs_of_pos ht']
      have h1 := ht'.ne'
      have h2 := hAl.ne'
      calc t * |deriv sincLogProfile (t * A + t * l)| ≤ t * (C / (t * A + t * l)) := mul_le_mul_of_nonneg_left hk ht
        _ = C / (A + l) := by rw [hx]; field_simp
        _ ≤ (2 + 10 * |C|) / (A + l) := div_le_div_of_nonneg_right hC0 hAl.le
  · rw [farInteractionTerm_eq, deriv_comp_affine_add_const]
    have hx : (1 - t * A) + (-t) * l = 1 - t * (A + l) := by ring
    have h0 : 0 ≤ t * (A + l) := mul_nonneg ht hAl.le
    rw [hx, deriv_logSincProfile_eq ⟨by linarith, by linarith⟩, abs_mul, abs_neg, abs_of_nonneg ht]
    have hy : 1 / 10 ≤ 1 - t * (A + l) := by linarith
    have hk := (hC (1 - t * (A + l)) (by linarith) (by linarith)).1
    have h3 : C / (1 - t * (A + l)) ≤ |C| / (1 - t * (A + l)) :=
      div_le_div_of_nonneg_right (le_abs_self C) (by linarith)
    have h4 : |C| / (1 - t * (A + l)) ≤ 10 * |C| := by
      rw [div_le_iff₀ (by linarith)]; nlinarith [abs_nonneg C]
    calc t * |deriv sincLogProfile (1 - t * (A + l))| ≤ t * (10 * |C|) :=
          mul_le_mul_of_nonneg_left (hk.trans (h3.trans h4)) ht
      _ ≤ (2 + 10 * |C|) * t := by nlinarith

theorem isSmoothNear_selfInteractionTerm_and_farInteractionTerm (A : ℝ) (hA : 0 < A) (z : ℝ × ℝ) (h0 : 0 < A + z.2) (h1 : |z.1 * A| < 1)
    (h2 : |z.1 * (A + z.2)| < 1) :
    IsSmoothNear (fun z : ℝ × ℝ => selfInteractionTerm A z.1 z.2) z ∧ IsSmoothNear (fun z : ℝ × ℝ => farInteractionTerm A z.1 z.2) z := by
  have hU := isOpen_setOf_pos_and_abs_lt_one_and_abs_lt_one (f := fun z : ℝ × ℝ => A + z.2) (g := fun z : ℝ × ℝ => z.1 * A)
    (h := fun z : ℝ × ℝ => z.1 * (A + z.2)) (by fun_prop) (by fun_prop) (by fun_prop)
  have hz : z ∈ {x : ℝ × ℝ | 0 < A + x.2 ∧ |x.1 * A| < 1 ∧ |x.1 * (A + x.2)| < 1} := ⟨h0, h1, h2⟩
  refine ⟨isSmoothNear_of_isOpen_of_contDiffAt hU ?_ hz, isSmoothNear_of_isOpen_of_contDiffAt hU ?_ hz⟩
  · rintro z' ⟨a, b, c⟩
    show ContDiffAt ℝ ∞ (fun z : ℝ × ℝ =>
      -2 * Real.log ((A + z.2) / A) + regularizedLogSincProfile (z.1 * (A + z.2)) - regularizedLogSincProfile (z.1 * A)) z'
    exact ((contDiffAt_const.mul ((by fun_prop : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => (A + z.2) / A) z').log
      (div_pos a hA).ne')).add ((contDiffAt_regularizedLogSincProfile (y := z'.1 * (A + z'.2)) (abs_lt.1 c)).comp
        (f := fun z : ℝ × ℝ => z.1 * (A + z.2)) z' (by fun_prop))).sub
      ((contDiffAt_regularizedLogSincProfile (y := z'.1 * A) (abs_lt.1 b)).comp (f := fun z : ℝ × ℝ => z.1 * A) z' (by fun_prop))
  · rintro z' ⟨a, b, c⟩
    show ContDiffAt ℝ ∞ (fun z : ℝ × ℝ => logSincProfile (1 - z.1 * (A + z.2)) - logSincProfile (1 - z.1 * A)) z'
    exact ((contDiffAt_logSincProfile (y := 1 - z'.1 * (A + z'.2)) ⟨by linarith [(abs_lt.1 c).2], by linarith [(abs_lt.1 c).1]⟩).comp
        (f := fun z : ℝ × ℝ => 1 - z.1 * (A + z.2)) z' (by fun_prop)).sub
      ((contDiffAt_logSincProfile (y := 1 - z'.1 * A) ⟨by linarith [(abs_lt.1 b).2], by linarith [(abs_lt.1 b).1]⟩).comp
        (f := fun z : ℝ × ℝ => 1 - z.1 * A) z' (by fun_prop))

end LogSincProfileConvexity

namespace BubbleGluing

theorem profileFunctionProperties [Fact SincLogProfileProperties] : ProfileFunctionProperties where
  contDiff_sinc_and_pos := ⟨LogSincProfileConvexity.contDiff_sinc, fun x hx => LogSincProfileConvexity.sinc_pos x (abs_lt.1 hx).1 (abs_lt.1 hx).2⟩
  profile_isSmoothNear := fun _ hy => LogSincProfileConvexity.isSmoothNear_of_isOpen_of_contDiffAt isOpen_Ioo (fun _ hz => LogSincProfileConvexity.contDiffAt_logSincProfile hz) hy
  regularizedProfile_isSmoothNear := fun _ hy => LogSincProfileConvexity.isSmoothNear_of_isOpen_of_contDiffAt isOpen_Ioo (fun _ hz => LogSincProfileConvexity.contDiffAt_regularizedLogSincProfile hz) hy
  profile_one_and_regularized_zero := ⟨by simp [logSincProfile], by simp [regularizedLogSincProfile]⟩
  profile_eq_neg_two_log_add := fun _ hy => LogSincProfileConvexity.logSincProfile_eq_neg_two_mul_log_add hy.1 hy.2
  profile_add_profile_one_sub := fun y hy => by
    rw [LogSincProfileConvexity.logSincProfile_eqOn_sincLogProfile ⟨hy.1, by linarith [hy.2]⟩,
      LogSincProfileConvexity.logSincProfile_eqOn_sincLogProfile ⟨by linarith [hy.2], by linarith [hy.1]⟩]
    exact (Fact.out : SincLogProfileProperties).add_apply_one_sub y hy.1 hy.2
  inv_sq_le_deriv_deriv_profile := fun _ hy => by
    rw [inv_eq_one_div]; exact LogSincProfileConvexity.one_div_sq_le_deriv_deriv_logSincProfile ⟨hy.1, by linarith [hy.2]⟩
  ownTerm_eq_sub_profile := fun A t l hA ht htA hAl htl => by
    rw [LogSincProfileConvexity.logSincProfile_eq_neg_two_mul_log_add (mul_pos ht hAl) htl, LogSincProfileConvexity.logSincProfile_eq_neg_two_mul_log_add (mul_pos ht hA) htA]
    simp only [selfInteractionTerm]
    rw [Real.log_div hAl.ne' hA.ne', Real.log_mul ht.ne' hAl.ne', Real.log_mul ht.ne' hA.ne']
    ring
  inv_sq_le_deriv_deriv_ownTerm := fun _ _ _ hA ht hAl htl => ⟨LogSincProfileConvexity.isSmoothNear_selfInteractionTerm hA ht hAl htl, LogSincProfileConvexity.inv_sq_le_deriv_deriv_selfInteractionTerm hA ht hAl htl⟩
  deriv_deriv_farTerm_nonneg := fun _ _ _ ht hAl htl => LogSincProfileConvexity.isSmoothNear_and_deriv_deriv_nonneg_farInteractionTerm ht hAl htl
  exists_abs_deriv_le := LogSincProfileConvexity.exists_abs_le_of_mul_le_nine_div_ten
  isSmoothNear_jointly := fun A hA z h0 h1 h2 => LogSincProfileConvexity.isSmoothNear_selfInteractionTerm_and_farInteractionTerm A hA z h0 h1 h2

instance instFactProfileFunctionProperties [Fact SincLogProfileProperties] : Fact ProfileFunctionProperties := ⟨profileFunctionProperties⟩

end BubbleGluing
end MonopoleEquations
