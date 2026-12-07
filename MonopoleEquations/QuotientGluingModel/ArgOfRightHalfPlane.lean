import MonopoleEquations.QuotientGluingModel.QuotientModelGluedPairs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Real.Pi.Bounds
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleCollarCurves
open MonopoleEquations.BubbleGluing

theorem arg_ofReal_mul_exp_mul_I {r θ : ℝ} (hr : 0 < r) (h1 : -π < θ) (h2 : θ ≤ π) :
    arg ((r : ℂ) * exp ((θ : ℂ) * I)) = θ := by
  rw [arg_real_mul _ hr, exp_mul_I]
  exact arg_cos_add_sin_mul_I ⟨h1, h2⟩

theorem phase_ofReal_mul_exp_mul_I {r θ : ℝ} (hr : 0 < r) : phase ((r : ℂ) * exp ((θ : ℂ) * I)) = Circle.exp θ := by
  apply Circle.ext
  set z : ℂ := (r : ℂ) * exp ((θ : ℂ) * I) with hz
  have hn : ‖z‖ = r := by
    rw [hz, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg hr.le]
  have h := norm_mul_exp_arg_mul_I z
  rw [hn] at h
  show exp ((arg z : ℂ) * I) = exp ((θ : ℂ) * I)
  have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
  exact mul_left_cancel₀ hr' (h.trans hz)

theorem abs_arg_lt_pi_div_two_of_re_pos {a : ℂ} (ha : 0 < a.re) : |arg a| < π / 2 :=
  abs_arg_lt_pi_div_two_iff.2 (Or.inl ha)

theorem arg_div_of_re_pos {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    arg (a / b) = arg a - arg b := by
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_re] at ha; exact lt_irrefl _ ha
  have hb0 : b ≠ 0 := fun h => by rw [h, zero_re] at hb; exact lt_irrefl _ hb
  have h1 := abs_arg_lt_pi_div_two_of_re_pos ha
  have h2 := abs_arg_lt_pi_div_two_of_re_pos hb
  have hpa := norm_pos_iff.2 ha0
  have hpb := norm_pos_iff.2 hb0
  have e : a / b = ((‖a‖ / ‖b‖ : ℝ) : ℂ) * exp (((arg a - arg b : ℝ) : ℂ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I a, ← norm_mul_exp_arg_mul_I b]
    have : exp (((arg a - arg b : ℝ) : ℂ) * I) = exp ((arg a : ℂ) * I) / exp ((arg b : ℂ) * I) := by
      rw [← Complex.exp_sub]; push_cast; ring_nf
    rw [this]
    have : exp ((arg b : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
    have : ((‖b‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hpb.ne'
    push_cast
    field_simp
  rw [e, arg_ofReal_mul_exp_mul_I (div_pos hpa hpb)]
  · have := abs_lt.1 h1; have := abs_lt.1 h2; linarith
  · have := abs_lt.1 h1; have := abs_lt.1 h2; linarith

theorem arg_conj_of_re_pos {a : ℂ} (ha : 0 < a.re) : arg (conj a) = -arg a := by
  rw [arg_conj, if_neg]
  intro h; rw [arg_eq_pi_iff] at h; linarith [h.1]

theorem two_sub_ofReal_mul_I_ne_zero (t : ℝ) : (2 : ℂ) - t * I ≠ 0 := by
  intro h; have := congrArg Complex.re h; simp at this

theorem exp_two_arctan_half_mul_I (t : ℝ) :
    exp (((2 * Real.arctan (t / 2) : ℝ) : ℂ) * I) = (2 + t * I) / (2 - t * I) := by
  have hs : (0 : ℝ) < √(1 + (t / 2) ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hs2 : (√(1 + (t / 2) ^ 2)) ^ 2 = 1 + (t / 2) ^ 2 := Real.sq_sqrt (by positivity)
  have e1 : exp (((2 * Real.arctan (t / 2) : ℝ) : ℂ) * I) =
      exp ((Real.arctan (t / 2) : ℂ) * I) * exp ((Real.arctan (t / 2) : ℂ) * I) := by
    rw [← Complex.exp_add]; push_cast; ring_nf
  rw [e1, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan,
    eq_div_iff (two_sub_ofReal_mul_I_ne_zero t)]
  set s := √(1 + (t / 2) ^ 2)
  have hs' : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs.ne'
  have hs2' : (s : ℂ) ^ 2 = 1 + ((t : ℂ) / 2) ^ 2 := by exact_mod_cast hs2
  push_cast
  field_simp
  rw [hs2']
  ring_nf
  have : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  rw [this]; ring_nf; rw [I_sq]; ring

theorem localCoordAtOne_two_add_div_two_sub (t : ℝ) : localCoordAtOne ((2 + t * I) / (2 - t * I)) = t * I := by
  have h := two_sub_ofReal_mul_I_ne_zero t
  unfold localCoordAtOne
  rw [div_add_one h, div_sub_one h]
  have h4 : (2 + t * I + (2 - t * I)) = (4 : ℂ) := by ring
  rw [h4]
  field_simp
  ring

end MonopoleEquations.BubbleCollarCurves
