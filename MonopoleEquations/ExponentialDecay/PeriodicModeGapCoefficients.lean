import Mathlib

open MeasureTheory Complex Set Real

noncomputable section
namespace MonopoleEquations
namespace PeriodicModeGap

lemma zero_lt_pi : (0 : ℝ) < π := Real.pi_pos

lemma intervalModeCoeff_add {a b : ℝ} (hab : a < b) (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (k : ℤ) : fourierCoeffOn hab (fun x => f x + g x) k =
      fourierCoeffOn hab f k + fourierCoeffOn hab g k := by
  have hc : Continuous (fun x : ℝ => fourier (-k) (x : AddCircle (b - a))) :=
    (map_continuous (fourier (-k))).comp (AddCircle.continuous_mk' _)
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral,
    ← smul_add]
  congr 1
  simp_rw [smul_add]
  exact intervalIntegral.integral_add ((hc.smul hf).intervalIntegrable _ _)
    ((hc.smul hg).intervalIntegrable _ _)

lemma intervalModeCoeff_deriv_of_periodic (g : ℝ → ℂ) (hg : ContDiff ℝ 1 g) (hp : Function.Periodic g π)
    (k : ℤ) : fourierCoeffOn zero_lt_pi (deriv g) k = (2 * k * I) * fourierCoeffOn zero_lt_pi g k := by
  have hd : ∀ x, HasDerivAt g (deriv g x) x := fun x => (hg.differentiable one_ne_zero x).hasDerivAt
  have hdc : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hgT : g π = g 0 := by simpa using hp 0
  by_cases hk : k = 0
  · subst hk
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul, Int.cast_zero, mul_zero, zero_mul]
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => (hd x).differentiableAt) (hdc.intervalIntegrable _ _),
      hgT, sub_self, smul_zero]
  · have h := fourierCoeffOn_of_hasDerivAt zero_lt_pi hk (fun x _ => hd x) (hdc.intervalIntegrable _ _)
    rw [hgT, sub_self, mul_zero, zero_sub] at h
    rw [h]
    have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr pi_ne_zero
    have hk' : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
    push_cast
    field_simp
    ring_nf

lemma memLp_two_restrict_Ioc_of_continuous (f : ℝ → ℂ) (hf : Continuous f) (a b : ℝ) :
    MemLp f 2 (volume.restrict (Ioc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc a b))
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hC x (Ioc_subset_Icc_self hx))

lemma intervalModeCoeff_deriv_add_mul_I (g : ℝ → ℂ) (α : ℝ) (hg : ContDiff ℝ 1 g) (hp : Function.Periodic g π) (k : ℤ) :
    fourierCoeffOn zero_lt_pi (fun θ => deriv g θ + ((α : ℂ) * I) * g θ) k =
      (((2 * k + α : ℝ) : ℂ) * I) * fourierCoeffOn zero_lt_pi g k := by
  have hdc : Continuous (deriv g) := hg.continuous_deriv le_rfl
  rw [intervalModeCoeff_add zero_lt_pi (deriv g) (fun x => ((α : ℂ) * I) * g x) hdc
    (continuous_const.mul hg.continuous), fourierCoeffOn.const_mul, intervalModeCoeff_deriv_of_periodic g hg hp]
  push_cast; ring

theorem integral_norm_sq_le_integral_twisted_deriv_of_gap (h G : ℝ → ℂ) (α : ℝ) (hh : ContDiff ℝ 1 h) (hG : ContDiff ℝ 1 G)
    (hhp : Function.Periodic h π) (hGp : Function.Periodic G π)
    (hgap : ∀ j : ℤ, 2 * (j : ℝ) + α = 0 ∨ 1 / 2 ≤ |2 * (j : ℝ) + α|)
    (hHG : ∀ θ, G θ = deriv h θ + ((α : ℂ) * I) * h θ) :
    (1 / 2 : ℝ) ^ 2 * ∫ θ in (0 : ℝ)..π, ‖G θ‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..π, ‖deriv G θ + ((α : ℂ) * I) * G θ‖ ^ 2 := by
  have hGe : G = fun θ => deriv h θ + ((α : ℂ) * I) * h θ := funext hHG
  have cG : ∀ k : ℤ, fourierCoeffOn zero_lt_pi G k =
      (((2 * k + α : ℝ) : ℂ) * I) * fourierCoeffOn zero_lt_pi h k := by
    intro k; rw [hGe]; exact intervalModeCoeff_deriv_add_mul_I h α hh hhp k
  have cH := intervalModeCoeff_deriv_add_mul_I G α hG hGp
  have hcont : Continuous (fun θ => deriv G θ + ((α : ℂ) * I) * G θ) :=
    (hG.continuous_deriv le_rfl).add (continuous_const.mul hG.continuous)
  have P1 := hasSum_sq_fourierCoeffOn zero_lt_pi (memLp_two_restrict_Ioc_of_continuous G hG.continuous 0 π)
  have hparseval := hasSum_sq_fourierCoeffOn zero_lt_pi (memLp_two_restrict_Ioc_of_continuous _ hcont 0 π)
  have P3 := P1.mul_left ((1 / 2 : ℝ) ^ 2)
  have hle := hasSum_le (fun k => ?_) P3 hparseval
  · simp only [smul_eq_mul, sub_zero] at hle
    rw [mul_left_comm] at hle
    exact le_of_mul_le_mul_left hle (inv_pos.mpr zero_lt_pi)
  · rw [cH k, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    rcases hgap k with h0 | h1
    · have : fourierCoeffOn zero_lt_pi G k = 0 := by rw [cG k, h0]; simp
      rw [this]; simp
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact pow_le_pow_left₀ (by norm_num) h1 2

end PeriodicModeGap
end MonopoleEquations
