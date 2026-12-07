import Mathlib
import MonopoleEquations.RadialAndCylinderGauges.DbarEstimatesAndGauges
open MeasureTheory Complex Set Real

noncomputable section
namespace MonopoleEquations
namespace TwistedPeriodicDerivInequality

lemma zero_lt_pi : (0 : ℝ) < π := Real.pi_pos

lemma intervalFrequencyCoeff_add {a b : ℝ} (hab : a < b) (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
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

lemma intervalFrequencyCoeff_deriv_of_periodic_pi (g : ℝ → ℂ) (hg : ContDiff ℝ 1 g) (hp : Function.Periodic g π)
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

lemma memLp_two_of_continuous (f : ℝ → ℂ) (hf : Continuous f) (a b : ℝ) :
    MemLp f 2 (volume.restrict (Ioc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc a b))
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hC x (Ioc_subset_Icc_self hx))

lemma sq_mul_integral_norm_sq_le_integral_twisted_deriv (g : ℝ → ℂ) (α c : ℝ) (hg : ContDiff ℝ 1 g) (hc : 0 ≤ c)
    (hαc : ∀ j : ℤ, c ≤ |α + 2 * j|) (hp : Function.Periodic g π) :
    c ^ 2 * ∫ θ in (0 : ℝ)..π, ‖g θ‖ ^ 2 ≤
      ∫ θ in (0 : ℝ)..π, ‖deriv g θ + ((α : ℂ) * I) * g θ‖ ^ 2 := by
  have hdc : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hgc := hg.continuous
  set h : ℝ → ℂ := fun θ => deriv g θ + ((α : ℂ) * I) * g θ with hh
  have hcont : Continuous h := hdc.add (continuous_const.mul hgc)
  have hcoef : ∀ k : ℤ, fourierCoeffOn zero_lt_pi h k =
      (((2 * k + α : ℝ) : ℂ) * I) * fourierCoeffOn zero_lt_pi g k := by
    intro k
    rw [hh, intervalFrequencyCoeff_add zero_lt_pi (deriv g) (fun x => ((α : ℂ) * I) * g x) hdc
      (continuous_const.mul hgc), fourierCoeffOn.const_mul, intervalFrequencyCoeff_deriv_of_periodic_pi g hg hp]
    push_cast; ring
  have P1 := hasSum_sq_fourierCoeffOn zero_lt_pi (memLp_two_of_continuous g hgc 0 π)
  have hsum_h := hasSum_sq_fourierCoeffOn zero_lt_pi (memLp_two_of_continuous h hcont 0 π)
  have P3 := P1.mul_left (c ^ 2)
  have hle := hasSum_le (fun k => ?_) P3 hsum_h
  · simp only [smul_eq_mul, sub_zero] at hle
    rw [mul_left_comm] at hle
    exact le_of_mul_le_mul_left hle (inv_pos.mpr zero_lt_pi)
  · rw [hcoef, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h1 := hαc k
    rw [add_comm] at h1
    exact pow_le_pow_left₀ hc h1 2

end TwistedPeriodicDerivInequality

open TwistedPeriodicDerivInequality in
theorem twistedDerivL2LowerBound_holds : TwistedDerivL2LowerBound := by
  intro f a κ hf hκ hak hp
  set e : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * (-(a : ℂ) * I)) with he
  have he1 : ∀ θ, ‖e θ‖ = 1 := by
    intro θ; simp [he, Complex.norm_exp]
  have hed : ∀ θ, HasDerivAt e (e θ * (-(a : ℂ) * I)) θ := by
    intro θ
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * (-(a : ℂ) * I)) (1 * (-(a : ℂ) * I)) θ :=
      (hasDerivAt_id θ).ofReal_comp.mul_const _
    have h2 := h1.cexp
    rw [one_mul] at h2
    exact h2
  have hec : ContDiff ℝ 1 e := by
    have : ContDiff ℝ 1 (fun x : ℝ => (x : ℂ) * (-(a : ℂ) * I)) :=
      ofRealCLM.contDiff.mul contDiff_const
    exact Complex.contDiff_exp.comp this
  set g : ℝ → ℂ := fun θ => e θ * f θ with hg
  have hgc : ContDiff ℝ 1 g := hec.mul hf
  have hfd : ∀ θ, HasDerivAt f (deriv f θ) θ := fun θ => (hf.differentiable one_ne_zero θ).hasDerivAt
  have hgd : ∀ θ, deriv g θ = e θ * (-(a : ℂ) * I) * f θ + e θ * deriv f θ := fun θ =>
    ((hed θ).mul (hfd θ)).deriv
  have hgp : Function.Periodic g π := by
    intro θ
    simp only [hg, he]
    rw [hp θ, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have key := sq_mul_integral_norm_sq_le_integral_twisted_deriv g a κ hgc hκ hak hgp
  have hn1 : ∀ θ, ‖g θ‖ ^ 2 = ‖f θ‖ ^ 2 := fun θ => by simp [hg, he1]
  have hn2 : ∀ θ, ‖deriv g θ + ((a : ℂ) * I) * g θ‖ ^ 2 = ‖deriv f θ‖ ^ 2 := fun θ => by
    rw [hgd θ]
    have : e θ * (-(a : ℂ) * I) * f θ + e θ * deriv f θ + ((a : ℂ) * I) * (e θ * f θ)
      = e θ * deriv f θ := by ring
    simp only [hg]
    rw [this, norm_mul, he1, one_mul]
  simp only [hn1, hn2] at key
  exact key

instance instFactTwistedDerivL2LowerBound : Fact TwistedDerivL2LowerBound := ⟨twistedDerivL2LowerBound_holds⟩

end MonopoleEquations
