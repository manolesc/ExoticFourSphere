import Mathlib
import MonopoleEquations.RadialAndCylinderGauges.RemovableSingularities
open scoped Quaternion
noncomputable section
namespace MonopoleEquations
namespace IsotropyCubeCriterion
open PlanarFieldEquations

lemma quaternionExpJ_mul_quaternionExpJ (a b : ℝ) : quaternionExpJ a * quaternionExpJ b = quaternionExpJ (a + b) := by
  ext <;> simp [quaternionExpJ, Real.cos_add, Real.sin_add] <;> ring

lemma star_quaternionExpJ (a : ℝ) : star (quaternionExpJ a) = quaternionExpJ (-a) := by
  ext <;> simp [quaternionExpJ]

lemma quaternionExpJ_zero : quaternionExpJ 0 = 1 := by
  ext <;> simp [quaternionExpJ]

lemma quaternionExpJ_mul_star_imaginaryUnits_one (a : ℝ) : quaternionExpJ a * star (imaginaryUnits 1) = quaternionExpJ (a - Real.pi / 2) := by
  ext <;> simp [quaternionExpJ, imaginaryUnits, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]

lemma quaternionExpJ_pow_three (a : ℝ) : quaternionExpJ a ^ 3 = quaternionExpJ (3 * a) := by
  rw [pow_succ, pow_succ, pow_one, quaternionExpJ_mul_quaternionExpJ, quaternionExpJ_mul_quaternionExpJ]; ring_nf

lemma cexp_pow_three (x : ℂ) : Complex.exp x ^ 3 = Complex.exp (3 * x) := by
  rw [← Complex.exp_nat_mul]; norm_num

lemma normSq_quaternionExpJ (a : ℝ) : Quaternion.normSq (quaternionExpJ a) = 1 := by
  rw [Quaternion.normSq_def']; simp [quaternionExpJ]

lemma star_mul_self_eq_one_iff_normSq_eq_one (q : ℍ) : star q * q = 1 ↔ Quaternion.normSq q = 1 := by
  rw [Quaternion.star_mul_self]
  constructor
  · intro h; simpa using congrArg (fun p : ℍ => p.re) h
  · intro h; rw [h]; simp

lemma mul_star_self_eq_one_iff_normSq_eq_one (q : ℍ) : q * star q = 1 ↔ Quaternion.normSq q = 1 := by
  rw [Quaternion.self_mul_star]
  constructor
  · intro h; simpa using congrArg (fun p : ℍ => p.re) h
  · intro h; rw [h]; simp

lemma star_mul_self_eq_one_iff_norm_eq_one (z : ℂ) : star z * z = 1 ↔ ‖z‖ = 1 := by
  rw [Complex.star_def, Complex.conj_mul']
  constructor
  · intro h
    have h' : ‖z‖ ^ 2 = 1 := by exact_mod_cast h
    have := norm_nonneg z
    nlinarith
  · intro h; rw [h]; norm_num

lemma mul_star_self_eq_one_iff_norm_eq_one (z : ℂ) : z * star z = 1 ↔ ‖z‖ = 1 := by
  rw [mul_comm]; exact star_mul_self_eq_one_iff_norm_eq_one z

lemma mem_unitary_gaugeAmbientAlgebra_iff (g : GaugeAmbientAlgebra 2 2) : g ∈ unitary (GaugeAmbientAlgebra 2 2) ↔
    (∀ i, Quaternion.normSq (g.1 i) = 1) ∧ ∀ k, ‖g.2 k‖ = 1 := by
  rw [Unitary.mem_iff]
  constructor
  · rintro ⟨h1, -⟩
    refine ⟨fun i => ?_, fun k => ?_⟩
    · have := congrArg (fun g : GaugeAmbientAlgebra 2 2 => g.1 i) h1
      simp only [Prod.fst_mul, Prod.fst_star, Pi.mul_apply, Pi.star_apply, Prod.fst_one,
        Pi.one_apply] at this
      exact (star_mul_self_eq_one_iff_normSq_eq_one _).1 this
    · have := congrArg (fun g : GaugeAmbientAlgebra 2 2 => g.2 k) h1
      simp only [Prod.snd_mul, Prod.snd_star, Pi.mul_apply, Pi.star_apply, Prod.snd_one,
        Pi.one_apply] at this
      exact (star_mul_self_eq_one_iff_norm_eq_one _).1 this
  · rintro ⟨h1, h2⟩
    refine ⟨Prod.ext (funext fun i => ?_) (funext fun k => ?_), Prod.ext (funext fun i => ?_) (funext fun k => ?_)⟩
    · exact (star_mul_self_eq_one_iff_normSq_eq_one _).2 (h1 i)
    · exact (star_mul_self_eq_one_iff_norm_eq_one _).2 (h2 k)
    · exact (mul_star_self_eq_one_iff_normSq_eq_one _).2 (h1 i)
    · exact (mul_star_self_eq_one_iff_norm_eq_one _).2 (h2 k)

lemma norm_cexp_ofReal_mul_ofReal_mul_I (a b : ℝ) : ‖Complex.exp (↑a * ↑b * Complex.I)‖ = 1 := by
  rw [show (↑a * ↑b * Complex.I : ℂ) = ↑(a * b) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma torusExp_mem_unitary (y : Fin 4 → ℝ) (θ : ℝ) : torusExp y θ ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [mem_unitary_gaugeAmbientAlgebra_iff]
  refine ⟨fun i => ?_, fun k => ?_⟩
  · fin_cases i <;> simp [torusExp, normSq_quaternionExpJ]
  · fin_cases k <;> simp [torusExp, norm_cexp_ofReal_mul_ofReal_mul_I]

lemma imaginaryUnitGauge_mem_unitary : imaginaryUnitGauge ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [mem_unitary_gaugeAmbientAlgebra_iff]
  refine ⟨fun i => ?_, fun k => ?_⟩
  · fin_cases i <;> simp [imaginaryUnitGauge, imaginaryUnits, Quaternion.normSq_def']
  · simp [imaginaryUnitGauge]

lemma typeIsotropy_eq (y : Fin 4 → ℝ) : typeIsotropy y = (![quaternionExpJ (Real.pi * y 0 - Real.pi / 2), quaternionExpJ (Real.pi * y 1 - Real.pi / 2)],
    ![Complex.exp (Real.pi * y 2 * Complex.I), Complex.exp (Real.pi * y 3 * Complex.I)]) := by
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
  · fin_cases i <;> simp [typeIsotropy, torusExp, imaginaryUnitGauge, ← quaternionExpJ_mul_star_imaginaryUnits_one, mul_comm]
  · fin_cases k <;> simp [typeIsotropy, torusExp, imaginaryUnitGauge]

lemma typeIsotropy_pow_three_eq (y : Fin 4 → ℝ) : typeIsotropy y ^ 3 = (![quaternionExpJ (3 * (Real.pi * y 0 - Real.pi / 2)),
    quaternionExpJ (3 * (Real.pi * y 1 - Real.pi / 2))],
    ![Complex.exp (3 * (Real.pi * y 2 * Complex.I)), Complex.exp (3 * (Real.pi * y 3 * Complex.I))]) := by
  rw [typeIsotropy_eq]
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
  · fin_cases i <;> simp [Pi.pow_apply, quaternionExpJ_pow_three]
  · fin_cases k <;> simp [Pi.pow_apply, cexp_pow_three]

end IsotropyCubeCriterion
end MonopoleEquations
