import Mathlib
open scoped ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace CylinderFramePeriodicity

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem apply_add_int_mul_of_periodic {H : ℂ → A} (hH : ∀ w, H (w + 2 * Real.pi * Complex.I) = H w) (n : ℤ) :
    ∀ w, H (w + n * (2 * Real.pi * Complex.I)) = H w := by
  induction n using Int.induction_on with
  | zero => intro w; simp
  | succ k ih =>
    intro w
    have e : w + ((k + 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
        (w + (k : ℤ) * (2 * Real.pi * Complex.I)) + 2 * Real.pi * Complex.I := by push_cast; ring
    rw [e, hH, ih]
  | pred k ih =>
    intro w
    have e : w + ((-(k : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I =
        w + (-(k : ℤ) : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [← hH, e, ih]

theorem apply_eq_of_exp_eq_of_periodic {H : ℂ → A} (hH : ∀ w, H (w + 2 * Real.pi * Complex.I) = H w) {x y : ℂ}
    (h : Complex.exp x = Complex.exp y) : H x = H y := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  rw [hn, apply_add_int_mul_of_periodic hH]

theorem apply_log_exp_of_periodic {H : ℂ → A} (hH : ∀ w, H (w + 2 * Real.pi * Complex.I) = H w) (w : ℂ) :
    H (Complex.log (Complex.exp w)) = H w :=
  apply_eq_of_exp_eq_of_periodic hH (Complex.exp_log (Complex.exp_ne_zero w))

theorem apply_log_neg_of_periodic {H : ℂ → A} (hH : ∀ w, H (w + 2 * Real.pi * Complex.I) = H w) {z : ℂ} (hz : z ≠ 0) :
    H (Complex.log (-z)) = H (Complex.log z + Real.pi * Complex.I) := by
  apply apply_eq_of_exp_eq_of_periodic hH
  rw [Complex.exp_log (neg_ne_zero.2 hz), Complex.exp_add, Complex.exp_log hz, Complex.exp_pi_mul_I]
  ring

theorem contDiffOn_comp_log_of_periodic {H : ℂ → A} (hH : ∀ w, H (w + 2 * Real.pi * Complex.I) = H w) (hs : ContDiff ℝ ∞ H) :
    ContDiffOn ℝ ∞ (fun z => H (Complex.log z)) {0}ᶜ := by
  intro z₀ hz₀
  have hz₀' : z₀ ≠ 0 := hz₀
  refine ContDiffAt.contDiffWithinAt ?_
  have hg : ContDiffAt ℝ ∞ (fun z => Complex.log z₀ + Complex.log (z / z₀)) z₀ := by
    have h1 : Complex.slitPlane (z₀ / z₀) := by rw [div_self hz₀']; exact Complex.one_mem_slitPlane
    have h2 : ContDiffAt ℂ ∞ (fun z : ℂ => z / z₀) z₀ := contDiffAt_id.div_const z₀
    have h3 : ContDiffAt ℂ ∞ (fun z : ℂ => Complex.log (z / z₀)) z₀ :=
      ContDiffAt.comp (f := fun z : ℂ => z / z₀) z₀ (Complex.contDiffAt_log h1) h2
    have : ContDiffAt ℂ ∞ (fun z => Complex.log z₀ + Complex.log (z / z₀)) z₀ :=
      contDiffAt_const.add h3
    exact this.restrict_scalars ℝ
  refine ((hs.contDiffAt).comp z₀ hg).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz₀'] with z hz
  apply apply_eq_of_exp_eq_of_periodic hH
  rw [Complex.exp_log hz, Complex.exp_add, Complex.exp_log hz₀', Complex.exp_log (div_ne_zero hz hz₀')]
  field_simp

end CylinderFramePeriodicity
end MonopoleEquations
