import MonopoleEquations.APrioriEstimates.APrioriHypotheses
open scoped ContDiff Topology
open Real
noncomputable section
namespace MonopoleEquations
namespace ExponentialDecayWeight

abbrev smoothTransition := Real.smoothTransition

theorem contDiff_smoothTransition : ContDiff ℝ ∞ smoothTransition := Real.smoothTransition.contDiff
theorem hasDerivAt_smoothTransition (u : ℝ) : HasDerivAt smoothTransition (deriv smoothTransition u) u :=
  (contDiff_smoothTransition.differentiable (by simp) u).hasDerivAt
theorem deriv_smoothTransition_eq_zero {u : ℝ} (h : u ≤ 0 ∨ 1 ≤ u) : deriv smoothTransition u = 0 := by
  rcases h with h | h
  · refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
    rw [show smoothTransition u = 0 from smoothTransition.zero_of_nonpos h]
    exact smoothTransition.nonneg y
  · refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
    rw [show smoothTransition u = 1 from smoothTransition.one_of_one_le h]
    exact smoothTransition.le_one y
theorem exists_abs_deriv_smoothTransition_le : ∃ cs > 0, ∀ u, |deriv smoothTransition u| ≤ cs := by
  have hc : Continuous (deriv smoothTransition) := contDiff_smoothTransition.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C| + 1, by positivity, fun u => ?_⟩
  by_cases h : u ∈ Set.Icc (0 : ℝ) 1
  · have := hC u h
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self C]
  · rw [deriv_smoothTransition_eq_zero (by rw [Set.mem_Icc, not_and_or, not_le, not_le] at h; exact h.imp le_of_lt le_of_lt)]
    simp only [abs_zero]; positivity

def weightExponent (i t : ℝ) : ℝ := i + 1 - (i + 1 - t) * smoothTransition (i + 1 - t)
def weightExponentDeriv (i t : ℝ) : ℝ := smoothTransition (i + 1 - t) + (i + 1 - t) * deriv smoothTransition (i + 1 - t)
def exponentialWeight (κ i t : ℝ) : ℝ := smoothStepUp (3 / 4) t * exp (κ * weightExponent i t)
def exponentialWeightDeriv (κ i t : ℝ) : ℝ :=
  4 * deriv smoothTransition (4 * (t - 3 / 4) + 1) * exp (κ * weightExponent i t) + κ * weightExponentDeriv i t * exponentialWeight κ i t

theorem contDiff_smoothStepUp (a : ℝ) : ContDiff ℝ ∞ (smoothStepUp a) :=
  contDiff_smoothTransition.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 4 * (t - a) + 1)
theorem contDiff_stepCutoff (a : ℝ) : ContDiff ℝ ∞ (stepCutoff a) :=
  contDiff_smoothTransition.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => a + 1 - t)
theorem contDiff_weightExponent (i : ℝ) : ContDiff ℝ ∞ (weightExponent i) :=
  contDiff_const.sub ((contDiff_const.sub contDiff_id).mul (contDiff_stepCutoff i))
theorem contDiff_exponentialWeight (κ i : ℝ) : ContDiff ℝ ∞ (exponentialWeight κ i) :=
  (contDiff_smoothStepUp _).mul (contDiff_const.mul (contDiff_weightExponent i)).exp
theorem hasDerivAt_stepCutoff (a t : ℝ) : HasDerivAt (stepCutoff a) (-deriv smoothTransition (a + 1 - t)) t := by
  have := (hasDerivAt_smoothTransition (a + 1 - t)).comp t ((hasDerivAt_id t).const_sub (a + 1))
  exact this.congr_deriv (by simp)
theorem hasDerivAt_smoothStepUp (a t : ℝ) : HasDerivAt (smoothStepUp a) (4 * deriv smoothTransition (4 * (t - a) + 1)) t := by
  have := (hasDerivAt_smoothTransition (4 * (t - a) + 1)).comp t ((((hasDerivAt_id t).sub_const a).const_mul 4).add_const 1)
  exact this.congr_deriv (by simp [mul_comm])
theorem hasDerivAt_weightExponent (i t : ℝ) : HasDerivAt (weightExponent i) (weightExponentDeriv i t) t := by
  have := (((hasDerivAt_id t).const_sub (i + 1)).mul (hasDerivAt_stepCutoff i t)).const_sub (i + 1)
  exact this.congr_deriv (by simp only [weightExponentDeriv, stepCutoff, id]; ring)
theorem hasDerivAt_exponentialWeight (κ i t : ℝ) : HasDerivAt (exponentialWeight κ i) (exponentialWeightDeriv κ i t) t := by
  have := (hasDerivAt_smoothStepUp (3 / 4) t).mul ((hasDerivAt_weightExponent i t).const_mul κ).exp
  exact this.congr_deriv (by simp only [exponentialWeightDeriv, exponentialWeight]; ring)

theorem smoothStepUp_nonneg (a t : ℝ) : 0 ≤ smoothStepUp a t := smoothTransition.nonneg _
theorem smoothStepUp_le_one (a t : ℝ) : smoothStepUp a t ≤ 1 := smoothTransition.le_one _
theorem smoothStepUp_eq_zero {a t : ℝ} (h : t ≤ a - 1 / 4) : smoothStepUp a t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)
theorem smoothStepUp_eq_one {a t : ℝ} (h : a ≤ t) : smoothStepUp a t = 1 :=
  smoothTransition.one_of_one_le (by linarith)
theorem stepCutoff_nonneg (a t : ℝ) : 0 ≤ stepCutoff a t := smoothTransition.nonneg _
theorem stepCutoff_le_one (a t : ℝ) : stepCutoff a t ≤ 1 := smoothTransition.le_one _
theorem stepCutoff_eq_zero {a t : ℝ} (h : a + 1 ≤ t) : stepCutoff a t = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)
theorem stepCutoff_eq_one {a t : ℝ} (h : t ≤ a) : stepCutoff a t = 1 :=
  smoothTransition.one_of_one_le (by linarith)
theorem exponentialWeight_nonneg (κ i t : ℝ) : 0 ≤ exponentialWeight κ i t := mul_nonneg (smoothStepUp_nonneg _ _) (exp_pos _).le
theorem exponentialWeight_eq_zero (κ i : ℝ) {t : ℝ} (h : t ≤ 1 / 2) : exponentialWeight κ i t = 0 := by
  rw [exponentialWeight, smoothStepUp_eq_zero (by linarith), zero_mul]

theorem weightExponent_le (i t : ℝ) : weightExponent i t ≤ i + 1 := by
  unfold weightExponent
  rcases le_total (i + 1 - t) 0 with h | h
  · rw [show smoothTransition (i + 1 - t) = 0 from smoothTransition.zero_of_nonpos h]; simp
  · linarith [mul_nonneg h (smoothTransition.nonneg (i + 1 - t))]
theorem le_weightExponent {i t : ℝ} (h : i ≤ t) : i ≤ weightExponent i t := by
  unfold weightExponent
  have h0 := smoothTransition.nonneg (i + 1 - t)
  have h1 := smoothTransition.le_one (i + 1 - t)
  nlinarith
theorem weightExponent_eq_self {i t : ℝ} (h : t ≤ i) : weightExponent i t = t := by
  unfold weightExponent
  rw [show smoothTransition (i + 1 - t) = 1 from smoothTransition.one_of_one_le (by linarith)]; ring
theorem abs_weightExponentDeriv_le {cs : ℝ} (hcs : ∀ u, |deriv smoothTransition u| ≤ cs) (i t : ℝ) : |weightExponentDeriv i t| ≤ 1 + cs := by
  unfold weightExponentDeriv
  generalize i + 1 - t = u
  have h0 := smoothTransition.nonneg u
  have h1 := smoothTransition.le_one u
  have h2 := hcs u
  have h3 : |u * deriv smoothTransition u| ≤ cs := by
    by_cases h : u ≤ 0 ∨ 1 ≤ u
    · rw [deriv_smoothTransition_eq_zero h, mul_zero, abs_zero]; exact (abs_nonneg _).trans h2
    · push Not at h
      rw [abs_mul, abs_of_pos h.1]
      nlinarith [abs_nonneg (deriv smoothTransition u)]
  rw [abs_le] at h3 ⊢
  constructor <;> linarith [h3.1, h3.2]
theorem exponentialWeightDeriv_eq_zero_of_add_one_le (κ : ℝ) {i t : ℝ} (hi : 3 / 4 ≤ i) (h : i + 1 ≤ t) : exponentialWeightDeriv κ i t = 0 := by
  unfold exponentialWeightDeriv weightExponentDeriv
  rw [deriv_smoothTransition_eq_zero (u := 4 * (t - 3 / 4) + 1) (Or.inr (by linarith)), deriv_smoothTransition_eq_zero (Or.inl (by linarith)),
    show smoothTransition (i + 1 - t) = 0 from smoothTransition.zero_of_nonpos (by linarith)]
  simp
theorem exponentialWeight_sq_le_exp {κ : ℝ} (hκ : 0 ≤ κ) (i t : ℝ) : exponentialWeight κ i t ^ 2 ≤ exp (2 * κ * (i + 1)) := by
  have h1 : exponentialWeight κ i t ≤ exp (κ * (i + 1)) :=
    (mul_le_of_le_one_left (exp_pos _).le (smoothStepUp_le_one _ _)).trans
      (exp_le_exp.2 (mul_le_mul_of_nonneg_left (weightExponent_le i t) hκ))
  calc exponentialWeight κ i t ^ 2 ≤ exp (κ * (i + 1)) ^ 2 := pow_le_pow_left₀ (exponentialWeight_nonneg _ _ _) h1 2
    _ = _ := by rw [← exp_nat_mul]; congr 1; push_cast; ring
theorem exp_mul_smoothStepUp_le_exponentialWeight_sq {κ : ℝ} (hκ : 0 ≤ κ) {i : ℝ} (hi : 3 / 4 ≤ i) (t : ℝ) :
    exp (2 * κ * i) * smoothStepUp (i + 1 / 4) t ≤ exponentialWeight κ i t ^ 2 := by
  rcases le_total t i with h | h
  · rw [smoothStepUp_eq_zero (by linarith), mul_zero]; positivity
  · have h1 : exp (κ * i) ≤ exponentialWeight κ i t := by
      rw [exponentialWeight, smoothStepUp_eq_one (hi.trans h), one_mul]
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_weightExponent h) hκ)
    calc exp (2 * κ * i) * smoothStepUp (i + 1 / 4) t ≤ exp (2 * κ * i) :=
          mul_le_of_le_one_right (exp_pos _).le (smoothStepUp_le_one _ _)
      _ = exp (κ * i) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le h1 2
theorem exponentialWeightDeriv_sq_le {cs κ i : ℝ} (hcs : ∀ u, |deriv smoothTransition u| ≤ cs) (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hi : 3 / 4 ≤ i)
    (t : ℝ) : exponentialWeightDeriv κ i t ^ 2 ≤ 2 * (4 * cs * exp 1) ^ 2 * smoothWindow (1 / 2) 1 t ^ 2 +
      2 * (κ * (1 + cs)) ^ 2 * exponentialWeight κ i t ^ 2 := by
  have h1 : (4 * deriv smoothTransition (4 * (t - 3 / 4) + 1) * exp (κ * weightExponent i t)) ^ 2 ≤
      (4 * cs * exp 1) ^ 2 * smoothWindow (1 / 2) 1 t ^ 2 := by
    by_cases h : 4 * (t - 3 / 4) + 1 ≤ 0 ∨ 1 ≤ 4 * (t - 3 / 4) + 1
    · rw [deriv_smoothTransition_eq_zero h]; simp only [mul_zero, zero_mul]; norm_num; positivity
    · push Not at h
      have hw : smoothWindow (1 / 2) 1 t = 1 := by
        rw [smoothWindow, smoothStepUp_eq_one (by linarith [h.1]), smoothStepUp_eq_one (by linarith [h.2]), mul_one]
      rw [hw, one_pow, mul_one, weightExponent_eq_self (by linarith [h.2])]
      refine sq_le_sq' ?_ ?_ <;>
      · have a1 : exp (κ * t) ≤ exp 1 := exp_le_exp.2 (by nlinarith [h.1, h.2])
        have a2 := abs_le.1 (hcs (4 * (t - 3 / 4) + 1))
        have a3 := exp_pos (κ * t)
        nlinarith [a2.1, a2.2]
  have h2 : (κ * weightExponentDeriv i t) ^ 2 ≤ (κ * (1 + cs)) ^ 2 := by
    have := abs_le.1 (abs_weightExponentDeriv_le hcs i t)
    exact sq_le_sq' (by nlinarith [this.1]) (by nlinarith [this.2])
  have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (exponentialWeight κ i t))
  unfold exponentialWeightDeriv
  nlinarith [sq_nonneg (4 * deriv smoothTransition (4 * (t - 3 / 4) + 1) * exp (κ * weightExponent i t) - κ * weightExponentDeriv i t * exponentialWeight κ i t)]

end ExponentialDecayWeight
end MonopoleEquations
