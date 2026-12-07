import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
open scoped ContDiff Topology
open MeasureTheory Filter Metric
noncomputable section
namespace MonopoleEquations
namespace RadialIntegralDerivBounds
open PlanarFieldEquations

lemma sq_intervalIntegral_unit_le (h : ℝ → ℝ) (hc : Continuous h) :
    (∫ s in (0 : ℝ)..1, h s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, h s ^ 2 := by
  set c := ∫ s in (0 : ℝ)..1, h s
  have hi : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 1 :=
    fun f hf => hf.intervalIntegrable 0 1
  have key : ∫ s in (0 : ℝ)..1, 2 * c * h s ≤ ∫ s in (0 : ℝ)..1, (c ^ 2 + h s ^ 2) :=
    intervalIntegral.integral_mono_on zero_le_one (hi _ (by fun_prop)) (hi _ (by fun_prop))
      (fun s _ => by nlinarith [sq_nonneg (c - h s)])
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi _ continuous_const) (hi _ (by fun_prop)),
    intervalIntegral.integral_const] at key
  simp only [sub_zero, one_smul] at key
  nlinarith [key]

lemma setIntegral_ball_eq_ball_zero_add (f : ℂ → ℝ) (z₀ : ℂ) (R : ℝ) :
    ∫ z in ball z₀ R, f z = ∫ u in ball (0 : ℂ) R, f (z₀ + u) := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_add_left_eq_self (Set.indicator (ball z₀ R) f) z₀]
  congr 1
  ext u
  by_cases h : ‖u‖ < R <;> simp [dist_eq_norm, h]

lemma integrableOn_ball_of_continuous {f : ℂ → ℝ} (hf : Continuous f) (z₀ : ℂ) (R : ℝ) : IntegrableOn f (ball z₀ R) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall z₀ R)).mono_set ball_subset_closedBall

lemma setIntegral_ball_sq_mul_comp_homothety_le {H : ℂ → ℝ} (hH : Continuous H) (h0 : ∀ z, 0 ≤ H z) (z₀ : ℂ) {R s : ℝ} (hR : 0 < R)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∫ z in ball z₀ R, s ^ 2 * H (z₀ + s • (z - z₀)) ≤ ∫ z in ball z₀ R, H z := by
  rw [setIntegral_ball_eq_ball_zero_add]
  simp only [add_sub_cancel_left]
  have e1 := Measure.setIntegral_comp_smul (μ := volume) (fun v : ℂ => s ^ 2 * H (z₀ + v))
    (ball (0 : ℂ) R) hs0.ne'
  rw [e1, _root_.smul_ball hs0.ne', smul_zero, Complex.finrank_real_complex, integral_const_mul,
    Real.norm_eq_abs, abs_of_pos hs0, abs_of_pos (by positivity), smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul, ← setIntegral_ball_eq_ball_zero_add]
  exact setIntegral_mono_set (integrableOn_ball_of_continuous hH z₀ R) (ae_of_all _ (fun z => h0 z))
    (ball_subset_ball (by nlinarith)).eventuallyLE

lemma setIntegral_ball_intervalIntegral_sq_mul_le {H : ℂ → ℝ} (hH : Continuous H) (h0 : ∀ z, 0 ≤ H z) (z₀ : ℂ) {R : ℝ} (hR : 0 < R) :
    ∫ z in ball z₀ R, (∫ s in (0 : ℝ)..1, s ^ 2 * H (z₀ + s • (z - z₀))) ≤ ∫ z in ball z₀ R, H z := by
  have hk : Continuous (fun p : ℂ × ℝ => p.2 ^ 2 * H (z₀ + p.2 • (p.1 - z₀))) :=
    (continuous_snd.pow 2).mul (hH.comp (continuous_const.add
      (continuous_snd.smul (continuous_fst.sub continuous_const))))
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  have hint : Integrable (Function.uncurry fun (z : ℂ) (s : ℝ) => s ^ 2 * H (z₀ + s • (z - z₀)))
      ((volume.restrict (ball z₀ R)).prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hk.continuousOn.integrableOn_compact ((isCompact_closedBall z₀ R).prod isCompact_Icc)).mono_set
      (Set.prod_mono ball_subset_closedBall Set.Ioc_subset_Icc_self)
  rw [integral_integral_swap hint]
  calc ∫ s in Set.Ioc (0 : ℝ) 1, ∫ z in ball z₀ R, s ^ 2 * H (z₀ + s • (z - z₀))
      ≤ ∫ s in Set.Ioc (0 : ℝ) 1, ∫ z in ball z₀ R, H z := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ (fun s => integral_nonneg (fun z => by have := h0 (z₀ + s • (z - z₀)); positivity))
        · exact integrableOn_const (by simp)
        · exact (ae_restrict_iff' measurableSet_Ioc).2
            (ae_of_all _ fun s hs => setIntegral_ball_sq_mul_comp_homothety_le hH h0 z₀ hR hs.1 hs.2)
    _ = ∫ z in ball z₀ R, H z := by simp

lemma sq_le_and_pow_four_le_of_le_intervalIntegral {A : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (hA0 : 0 ≤ A)
    (hA : A ≤ ∫ s in (0 : ℝ)..1, s * g s) :
    A ^ 2 ≤ ∫ s in (0 : ℝ)..1, s ^ 2 * g s ^ 2 ∧ A ^ 4 ≤ ∫ s in (0 : ℝ)..1, s ^ 2 * g s ^ 4 := by
  have h2 := sq_intervalIntegral_unit_le (fun s => s * g s) (by fun_prop)
  have h4 := sq_intervalIntegral_unit_le (fun s => s ^ 2 * g s ^ 2) (by fun_prop)
  beta_reduce at h2 h4
  have hsq : ∀ s : ℝ, (s * g s) ^ 2 = s ^ 2 * g s ^ 2 := fun s => by ring
  simp only [hsq] at h2
  have hA2 : A ^ 2 ≤ (∫ s in (0 : ℝ)..1, s * g s) ^ 2 := pow_le_pow_left₀ hA0 hA 2
  refine ⟨hA2.trans h2, ?_⟩
  calc A ^ 4 = (A ^ 2) ^ 2 := by ring
    _ ≤ (∫ s in (0 : ℝ)..1, s ^ 2 * g s ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) (hA2.trans h2) 2
    _ ≤ ∫ s in (0 : ℝ)..1, (s ^ 2 * g s ^ 2) ^ 2 := h4
    _ ≤ ∫ s in (0 : ℝ)..1, s ^ 2 * g s ^ 4 := by
        apply intervalIntegral.integral_mono_on zero_le_one
          ((by fun_prop : Continuous fun s : ℝ => (s ^ 2 * g s ^ 2) ^ 2).intervalIntegrable 0 1)
          ((by fun_prop : Continuous fun s : ℝ => s ^ 2 * g s ^ 4).intervalIntegrable 0 1)
        intro s hs
        have h1 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
        have h3 : 0 ≤ s ^ 2 * g s ^ 4 := by positivity
        calc (s ^ 2 * g s ^ 2) ^ 2 = s ^ 2 * (s ^ 2 * g s ^ 4) := by ring
          _ ≤ 1 * (s ^ 2 * g s ^ 4) := mul_le_mul_of_nonneg_right h1 h3
          _ = s ^ 2 * g s ^ 4 := one_mul _

end RadialIntegralDerivBounds
end MonopoleEquations
