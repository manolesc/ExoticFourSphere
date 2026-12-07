import MonopoleEquations.NeckMetricEstimates.SincSum
open scoped ContDiff Topology Real
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace SincLogProfile

def logSincSum (y : ℝ) : ℝ := Real.log (sincSum y)

theorem contDiffOn_logSincSum : ContDiffOn ℝ ∞ logSincSum (Ioo (-1) 2) :=
  contDiff_sincSum.contDiffOn.log fun y hy => (sincSum_pos y hy.1 hy.2).ne'

theorem contDiffOn_deriv_logSincSum : ContDiffOn ℝ ∞ (deriv logSincSum) (Ioo (-1) 2) :=
  ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 contDiffOn_logSincSum).2

theorem contDiffOn_deriv_deriv_logSincSum : ContDiffOn ℝ ∞ (deriv (deriv logSincSum)) (Ioo (-1) 2) :=
  ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 contDiffOn_deriv_logSincSum).2

theorem deriv_sincLogProfile (y : ℝ) (h0 : 0 < y) (h1 : y < 2) : deriv sincLogProfile y = -2 * y⁻¹ - deriv logSincSum y := by
  have hL : DifferentiableAt ℝ logSincSum y :=
    (contDiffOn_logSincSum.contDiffAt (Ioo_mem_nhds (by linarith) h1)).differentiableAt (by simp)
  have := ((Real.hasDerivAt_log h0.ne').const_mul (-2)).sub hL.hasDerivAt
  exact this.deriv

theorem deriv_deriv_sincLogProfile (y : ℝ) (h0 : 0 < y) (h1 : y < 2) :
    deriv (deriv sincLogProfile) y = 2 * (y ^ 2)⁻¹ - deriv (deriv logSincSum) y := by
  have he : deriv sincLogProfile =ᶠ[𝓝 y] fun z => -2 * z⁻¹ - deriv logSincSum z := by
    filter_upwards [Ioo_mem_nhds h0 h1] with z hz using deriv_sincLogProfile z hz.1 hz.2
  rw [he.deriv_eq]
  have hL : DifferentiableAt ℝ (deriv logSincSum) y :=
    (contDiffOn_deriv_logSincSum.contDiffAt (Ioo_mem_nhds (by linarith) h1)).differentiableAt (by simp)
  have := ((hasDerivAt_inv h0.ne').const_mul (-2)).sub hL.hasDerivAt
  exact (this.congr_deriv (by ring)).deriv

def puncturedInterval : Set ℝ := Ioo 0 2 ∩ {z | z ≠ 1}

theorem isOpen_puncturedInterval : IsOpen puncturedInterval := isOpen_Ioo.inter isOpen_ne

theorem sin_pi_mul_ne_zero_of_mem (y : ℝ) (hy : y ∈ puncturedInterval) : Real.sin (π * y) ≠ 0 := by
  obtain ⟨⟨h0, h2⟩, h1⟩ := hy
  rcases lt_or_gt_of_ne (show y ≠ 1 from h1) with hl | hg
  · exact (sin_pi_mul_pos y h0 hl).ne'
  · exact (sin_pi_mul_neg_of_one_lt y hg h2).ne

def logSinQuotient (z : ℝ) : ℝ := Real.log (Real.sin (π * z)) - Real.log π - Real.log z - Real.log (1 - z)
def logSinQuotientDeriv (z : ℝ) : ℝ := π * Real.cos (π * z) / Real.sin (π * z) - z⁻¹ + (1 - z)⁻¹
def logSinQuotientSecondDeriv (z : ℝ) : ℝ := -π ^ 2 / Real.sin (π * z) ^ 2 + (z ^ 2)⁻¹ + ((1 - z) ^ 2)⁻¹

theorem logSincSum_eq_logSinQuotient (z : ℝ) (hz : z ∈ puncturedInterval) : logSincSum z = logSinQuotient z := by
  have hs := sin_pi_mul_ne_zero_of_mem z hz
  obtain ⟨⟨h0, _⟩, h1⟩ := hz
  have h1' : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  unfold logSincSum logSinQuotient
  rw [sincSum_eq z h0.ne' h1, Real.log_div hs (mul_ne_zero (mul_ne_zero Real.pi_ne_zero h0.ne') h1'),
    Real.log_mul (mul_ne_zero Real.pi_ne_zero h0.ne') h1', Real.log_mul Real.pi_ne_zero h0.ne']
  ring

theorem hasDerivAt_logSinQuotient (z : ℝ) (hz : z ∈ puncturedInterval) : HasDerivAt logSinQuotient (logSinQuotientDeriv z) z := by
  have hs := sin_pi_mul_ne_zero_of_mem z hz
  obtain ⟨⟨h0, _⟩, h1⟩ := hz
  have h1' : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hsin : HasDerivAt (fun z => Real.sin (π * z)) (Real.cos (π * z) * (π * 1)) z :=
    ((hasDerivAt_id' z).const_mul π).sin
  have := (((hsin.log hs).sub (hasDerivAt_const z (Real.log π))).sub (Real.hasDerivAt_log h0.ne')).sub
    (((hasDerivAt_id' z).const_sub 1).log h1')
  exact this.congr_deriv (by unfold logSinQuotientDeriv; ring)

theorem hasDerivAt_logSinQuotientDeriv (z : ℝ) (hz : z ∈ puncturedInterval) : HasDerivAt logSinQuotientDeriv (logSinQuotientSecondDeriv z) z := by
  have hs := sin_pi_mul_ne_zero_of_mem z hz
  obtain ⟨⟨h0, _⟩, h1⟩ := hz
  have h1' : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
  have hsin : HasDerivAt (fun z => Real.sin (π * z)) (Real.cos (π * z) * (π * 1)) z :=
    ((hasDerivAt_id' z).const_mul π).sin
  have hcos : HasDerivAt (fun z => Real.cos (π * z)) (-Real.sin (π * z) * (π * 1)) z :=
    ((hasDerivAt_id' z).const_mul π).cos
  have := ((((hcos.const_mul π).div hsin hs).sub (hasDerivAt_inv h0.ne')).add
    (((hasDerivAt_id' z).const_sub 1).inv h1'))
  refine HasDerivAt.congr_deriv (f := logSinQuotientDeriv) (by
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    simp only [logSinQuotientDeriv, Pi.add_apply, Pi.sub_apply, Pi.div_apply, Pi.inv_apply]) ?_
  · unfold logSinQuotientSecondDeriv
    have key : π * (-Real.sin (π * z) * (π * 1)) * Real.sin (π * z) -
        π * Real.cos (π * z) * (Real.cos (π * z) * (π * 1)) = -π ^ 2 := by
      have := Real.sin_sq_add_cos_sq (π * z)
      linear_combination (-π ^ 2) * this
    rw [key]; ring

theorem deriv_logSincSum (y : ℝ) (hy : y ∈ puncturedInterval) : deriv logSincSum y = logSinQuotientDeriv y := by
  have he : logSincSum =ᶠ[𝓝 y] logSinQuotient := by
    filter_upwards [isOpen_puncturedInterval.mem_nhds hy] with z hz using logSincSum_eq_logSinQuotient z hz
  rw [he.deriv_eq]; exact (hasDerivAt_logSinQuotient y hy).deriv

theorem deriv_deriv_logSincSum (y : ℝ) (hy : y ∈ puncturedInterval) : deriv (deriv logSincSum) y = logSinQuotientSecondDeriv y := by
  have he : deriv logSincSum =ᶠ[𝓝 y] logSinQuotientDeriv := by
    filter_upwards [isOpen_puncturedInterval.mem_nhds hy] with z hz using deriv_logSincSum z hz
  rw [he.deriv_eq]; exact (hasDerivAt_logSinQuotientDeriv y hy).deriv

theorem le_at_one_of_continuousAt_of_le {f g : ℝ → ℝ} (hf : ContinuousAt f 1) (hg : ContinuousAt g 1)
    (h : ∀ y ∈ Ioo (1 / 2 : ℝ) 1, f y ≤ g y) : f 1 ≤ g 1 :=
  le_of_tendsto_of_tendsto (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num)) h)

theorem contDiffOn_deriv_sincLogProfile : ContDiffOn ℝ ∞ (deriv sincLogProfile) (Ioo 0 2) :=
  ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 contDiffOn_sincLogProfile).2

theorem contDiffOn_deriv_deriv_sincLogProfile : ContDiffOn ℝ ∞ (deriv (deriv sincLogProfile)) (Ioo 0 2) :=
  ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 contDiffOn_deriv_sincLogProfile).2

theorem mul_cos_le_sin (x : ℝ) (h0 : 0 < x) (h1 : x < π) : x * Real.cos x ≤ Real.sin x := by
  rcases lt_or_ge x (π / 2) with hl | hg
  · have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith, hl⟩
    have := Real.le_tan h0.le hl
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at this
    exact this
  · have hc : Real.cos x ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le hg (by linarith)
    have hs : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi h0.le h1.le
    nlinarith

end SincLogProfile
end MonopoleEquations
