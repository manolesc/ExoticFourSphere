import MonopoleEquations.BubblingCompactness.RadialContraction
open scoped ContDiff Topology RealInnerProductSpace
open MeasureTheory Metric Filter Set Real
noncomputable section
namespace MonopoleEquations
namespace RadialContractionGauge

def logRadiusInterp (lm lr t : ℝ) : ℝ := lm + smoothTransition t * (lr - lm)

theorem continuous_smoothTransition : Continuous smoothTransition := smoothTransition.continuous

theorem hasDerivAt_logRadiusInterp (lm lr t : ℝ) :
    HasDerivAt (logRadiusInterp lm lr) (deriv smoothTransition t * (lr - lm)) t := by
  have h := ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero t).hasDerivAt
  exact (h.mul_const (lr - lm)).const_add lm

theorem integral_deriv_smoothTransition_mul_exp_le (a b d lm lr : ℝ) (hd : 0 < d) :
    ∫ t in (0 : ℝ)..1, deriv smoothTransition t * |lm - lr| *
        (exp (d * (log a - logRadiusInterp lm lr t)) + exp (d * (logRadiusInterp lm lr t - log b))) ≤
      (exp (d * (log a - lr)) + exp (d * (log a - lm)) + exp (d * (lr - log b)) +
        exp (d * (lm - log b))) / d := by
  set Φ : ℝ → ℝ := fun t => (-exp (d * (log a - logRadiusInterp lm lr t)) + exp (d * (logRadiusInterp lm lr t - log b))) / d
    with hΦ
  have hcu : Continuous (logRadiusInterp lm lr) := by unfold logRadiusInterp; fun_prop
  have hc := continuous_deriv_smoothTransition
  have hder : ∀ t, HasDerivAt Φ (deriv smoothTransition t * (lr - lm) *
      (exp (d * (log a - logRadiusInterp lm lr t)) + exp (d * (logRadiusInterp lm lr t - log b)))) t := by
    intro t
    have hu := hasDerivAt_logRadiusInterp lm lr t
    have h1 := ((hu.const_sub (log a)).const_mul d).exp
    have h2 := ((hu.sub_const (log b)).const_mul d).exp
    have h3 := (h1.neg.add h2).div_const d
    refine (show HasDerivAt Φ _ t from h3).congr_deriv ?_
    rw [div_eq_iff hd.ne']; ring
  have hint : IntervalIntegrable (fun t => deriv smoothTransition t * (lr - lm) *
      (exp (d * (log a - logRadiusInterp lm lr t)) + exp (d * (logRadiusInterp lm lr t - log b)))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) hint
  set J := ∫ t in (0 : ℝ)..1, deriv smoothTransition t *
      (exp (d * (log a - logRadiusInterp lm lr t)) + exp (d * (logRadiusInterp lm lr t - log b))) with hJ
  have e1 : (∫ t in (0 : ℝ)..1, deriv smoothTransition t * |lm - lr| *
        (exp (d * (log a - logRadiusInterp lm lr t)) + exp (d * (logRadiusInterp lm lr t - log b)))) = |lm - lr| * J := by
    rw [hJ, ← intervalIntegral.integral_const_mul]
    congr 1; funext t; ring
  have e2 : (∫ t in (0 : ℝ)..1, deriv smoothTransition t * (lr - lm) *
        (exp (d * (log a - logRadiusInterp lm lr t)) + exp (d * (logRadiusInterp lm lr t - log b)))) = (lr - lm) * J := by
    rw [hJ, ← intervalIntegral.integral_const_mul]
    congr 1; funext t; ring
  rw [e1]
  rw [e2] at hI
  have hu1 : logRadiusInterp lm lr 1 = lr := by simp [logRadiusInterp, smoothTransition.one_of_one_le le_rfl]
  have hu0 : logRadiusInterp lm lr 0 = lm := by simp [logRadiusInterp, smoothTransition.zero_of_nonpos le_rfl]
  have hΦ1 : Φ 1 - Φ 0 = (-exp (d * (log a - lr)) + exp (d * (lr - log b)) +
      exp (d * (log a - lm)) - exp (d * (lm - log b))) / d := by
    simp only [hΦ, hu1, hu0]; ring
  rw [hΦ1] at hI
  have habs : |lm - lr| * J ≤ |(lr - lm) * J| := by
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (le_abs_self J) (abs_nonneg _)
  refine habs.trans ?_
  rw [hI, abs_div, abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  have := exp_pos (d * (log a - lr)); have := exp_pos (d * (lr - log b))
  have := exp_pos (d * (log a - lm)); have := exp_pos (d * (lm - log b))
  rw [abs_le]; constructor <;> linarith

end RadialContractionGauge
end MonopoleEquations
