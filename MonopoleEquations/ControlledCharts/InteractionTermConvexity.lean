import MonopoleEquations.ControlledCharts.LogSincProfileConvexity
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations
namespace LogSincProfileConvexity
open BubbleGluing

theorem isOpen_setOf_pos_and_lt_one {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    IsOpen {x | 0 < f x ∧ g x < 1} :=
  (isOpen_lt continuous_const hf).inter (isOpen_lt hg continuous_const)

variable [hK : Fact SincLogProfileProperties]

theorem isSmoothNear_selfInteractionTerm {A t l : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hAl : 0 < A + l) (htl : t * (A + l) < 1) :
    IsSmoothNear (selfInteractionTerm A t) l := by
  refine isSmoothNear_of_isOpen_of_contDiffAt (s := {l' : ℝ | 0 < A + l' ∧ t * (A + l') < 1})
    (isOpen_setOf_pos_and_lt_one (f := fun l' => A + l') (g := fun l' => t * (A + l')) (by fun_prop) (by fun_prop))
    ?_ ⟨hAl, htl⟩
  intro l' ⟨h1, h2⟩
  have h3 : 0 ≤ t * (A + l') := mul_nonneg ht h1.le
  show ContDiffAt ℝ ∞ (fun l => -2 * Real.log ((A + l) / A) + regularizedLogSincProfile (t * (A + l)) - regularizedLogSincProfile (t * A)) l'
  exact ((contDiffAt_const.mul ((by fun_prop : ContDiffAt ℝ ∞ (fun l : ℝ => (A + l) / A) l').log
    (div_pos h1 hA).ne')).add ((contDiffAt_regularizedLogSincProfile (y := t * (A + l')) ⟨by linarith, h2⟩).comp
    (f := fun l => t * (A + l)) l' (by fun_prop))).sub contDiffAt_const

theorem selfInteractionTerm_zero_eventuallyEq {A l : ℝ} (hA : 0 < A) (hAl : 0 < A + l) :
    selfInteractionTerm A 0 =ᶠ[𝓝 l] fun l => -2 * Real.log (A + l) + 2 * Real.log A := by
  filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun l : ℝ => A + l)).mem_nhds hAl]
    with l' h
  simp only [selfInteractionTerm, zero_mul, sub_self, add_zero]
  rw [Real.log_div (ne_of_gt h) hA.ne']; ring

theorem selfInteractionTerm_eventuallyEq_of_pos {A t l : ℝ} (hA : 0 < A) (ht : 0 < t) (hAl : 0 < A + l) (htl : t * (A + l) < 1) :
    selfInteractionTerm A t =ᶠ[𝓝 l] fun l => logSincProfile (t * A + t * l) + (2 * Real.log A + 2 * Real.log t - regularizedLogSincProfile (t * A)) := by
  filter_upwards [(isOpen_setOf_pos_and_lt_one (f := fun l' => A + l') (g := fun l' => t * (A + l')) (by fun_prop)
    (by fun_prop)).mem_nhds (show l ∈ {l' : ℝ | 0 < A + l' ∧ t * (A + l') < 1} from ⟨hAl, htl⟩)]
    with l' h
  have hx : 0 < t * (A + l') := mul_pos ht h.1
  have e := logSincProfile_eq_neg_two_mul_log_add hx h.2
  simp only [selfInteractionTerm]
  rw [show t * A + t * l' = t * (A + l') by ring, e, Real.log_div h.1.ne' hA.ne',
    Real.log_mul ht.ne' h.1.ne']
  ring

theorem inv_sq_le_deriv_deriv_selfInteractionTerm {A t l : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hAl : 0 < A + l) (htl : t * (A + l) < 1) :
    ((A + l) ^ 2)⁻¹ ≤ deriv (deriv (selfInteractionTerm A t)) l := by
  rcases ht.eq_or_lt with rfl | ht'
  · rw [(selfInteractionTerm_zero_eventuallyEq hA hAl).deriv.deriv_eq, deriv_deriv_neg_two_mul_log_add_const]
    have : 0 ≤ ((A + l) ^ 2)⁻¹ := by positivity
    have e : 2 / (A + l) ^ 2 = 2 * ((A + l) ^ 2)⁻¹ := by ring
    rw [e]; linarith
  · rw [(selfInteractionTerm_eventuallyEq_of_pos hA ht' hAl htl).deriv.deriv_eq, deriv_deriv_comp_affine_add_const]
    have hx : t * A + t * l = t * (A + l) := by ring
    have hk := one_div_sq_le_deriv_deriv_logSincProfile (y := t * A + t * l) ⟨by rw [hx]; exact mul_pos ht' hAl, by rw [hx]; linarith⟩
    calc ((A + l) ^ 2)⁻¹ = t ^ 2 * (1 / (t * A + t * l) ^ 2) := by
          rw [hx, mul_pow]; field_simp
      _ ≤ t ^ 2 * deriv (deriv logSincProfile) (t * A + t * l) := mul_le_mul_of_nonneg_left hk (sq_nonneg t)

theorem farInteractionTerm_eq (A t : ℝ) :
    farInteractionTerm A t = fun l => logSincProfile ((1 - t * A) + (-t) * l) + (-logSincProfile (1 - t * A)) := by
  funext l; simp only [farInteractionTerm]; rw [show (1 - t * A) + (-t) * l = 1 - t * (A + l) by ring]; ring

theorem isSmoothNear_and_deriv_deriv_nonneg_farInteractionTerm {A t l : ℝ} (ht : 0 ≤ t) (hAl : 0 ≤ A + l) (htl : t * (A + l) < 1) :
    IsSmoothNear (farInteractionTerm A t) l ∧ 0 ≤ deriv (deriv (farInteractionTerm A t)) l := by
  refine ⟨isSmoothNear_of_isOpen_of_contDiffAt (s := {l' : ℝ | 0 < 1 + t * (A + l') ∧ t * (A + l') < 1})
    (isOpen_setOf_pos_and_lt_one (f := fun l' => 1 + t * (A + l')) (g := fun l' => t * (A + l')) (by fun_prop) (by fun_prop))
    ?_ ⟨by linarith [mul_nonneg ht hAl], htl⟩, ?_⟩
  · intro l' ⟨h1, h2⟩
    show ContDiffAt ℝ ∞ (fun l => logSincProfile (1 - t * (A + l)) - logSincProfile (1 - t * A)) l'
    exact ((contDiffAt_logSincProfile (y := 1 - t * (A + l')) ⟨by linarith, by linarith⟩).comp
      (f := fun l => 1 - t * (A + l)) l' (by fun_prop)).sub contDiffAt_const
  · rw [farInteractionTerm_eq, deriv_deriv_comp_affine_add_const]
    have hx : (1 - t * A) + (-t) * l = 1 - t * (A + l) := by ring
    have h0 : 0 ≤ t * (A + l) := mul_nonneg ht hAl
    have hk := one_div_sq_le_deriv_deriv_logSincProfile (y := (1 - t * A) + (-t) * l) ⟨by rw [hx]; linarith, by rw [hx]; linarith⟩
    have : 0 ≤ 1 / ((1 - t * A) + (-t) * l) ^ 2 := by positivity
    exact mul_nonneg (sq_nonneg _) (this.trans hk)

end LogSincProfileConvexity
end MonopoleEquations
