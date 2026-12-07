import Mathlib
open MeasureTheory Metric
noncomputable section
namespace MonopoleEquations
namespace ExcessDensityIntegrability

theorem inv_cosh_le_four_mul_inv_one_add_sq (x : ℝ) : (Real.cosh x)⁻¹ ≤ 4 * (1 + x ^ 2)⁻¹ := by
  have h1 : Real.exp |x| / 2 ≤ Real.cosh x := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    have := Real.exp_pos (-|x|)
    linarith
  have h2 := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
  have h4 : |x| ^ 2 = x ^ 2 := sq_abs x
  have h3 : (1 + x ^ 2) / 4 ≤ Real.cosh x := by nlinarith [abs_nonneg x]
  have hp : 0 < 1 + x ^ 2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hp, inv_mul_le_iff₀ (Real.cosh_pos x)]
  linarith

theorem integrable_inv_cosh : Integrable fun x : ℝ => (Real.cosh x)⁻¹ := by
  refine (integrable_inv_one_add_sq.const_mul 4).mono'
    (Real.continuous_cosh.inv₀ fun x => (Real.cosh_pos x).ne').aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (Real.cosh_pos x))]
  exact inv_cosh_le_four_mul_inv_one_add_sq x

theorem integrable_inv_cosh_mul_cosh : Integrable fun z : ℂ => (Real.cosh z.re * Real.cosh z.im)⁻¹ := by
  have h := integrable_inv_cosh.mul_prod integrable_inv_cosh
  rw [← Measure.volume_eq_prod] at h
  have e := (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).2 h
  refine e.congr (Filter.Eventually.of_forall fun z => ?_)
  simp [Function.comp]
  ring

def normRpowNegTwoThirdsOnDisc (z : ℂ) : ℝ := (closedBall (0 : ℂ) 1).indicator (fun z => ‖z‖ ^ (-(2 / 3 : ℝ))) z

theorem integrableOn_norm_rpow_neg_two_thirds_closedBall : IntegrableOn (fun z : ℂ => ‖z‖ ^ (-(2 / 3 : ℝ))) (closedBall 0 1) := by
  have h : IntegrableOn (fun z : ℂ => ‖z‖ ^ (-(2 / 3 : ℝ))) (ball 0 2) :=
    integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 2 / 3)
      (by rw [Complex.finrank_real_complex]; norm_num) (by rw [Complex.finrank_real_complex]; norm_num)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _), one_mul])
      ((continuous_norm.measurable.pow_const _).aestronglyMeasurable)
  exact h.mono_set (closedBall_subset_ball (by norm_num))

theorem integrable_normRpowNegTwoThirdsOnDisc : Integrable normRpowNegTwoThirdsOnDisc :=
  integrableOn_norm_rpow_neg_two_thirds_closedBall.integrable_indicator measurableSet_closedBall

theorem normRpowNegTwoThirdsOnDisc_nonneg (z : ℂ) : 0 ≤ normRpowNegTwoThirdsOnDisc z := by
  unfold normRpowNegTwoThirdsOnDisc
  exact Set.indicator_nonneg (fun z _ => Real.rpow_nonneg (norm_nonneg z) _) z

theorem normRpowNegTwoThirdsOnDisc_of_norm_le_one {z : ℂ} (h : ‖z‖ ≤ 1) : normRpowNegTwoThirdsOnDisc z = ‖z‖ ^ (-(2 / 3 : ℝ)) := by
  unfold normRpowNegTwoThirdsOnDisc
  rw [Set.indicator_of_mem (by simpa using h)]

theorem normRpowNegTwoThirdsOnDisc_of_one_lt_norm {z : ℂ} (h : 1 < ‖z‖) : normRpowNegTwoThirdsOnDisc z = 0 := by
  unfold normRpowNegTwoThirdsOnDisc
  rw [Set.indicator_of_notMem (by simpa using h)]

end ExcessDensityIntegrability
end MonopoleEquations
