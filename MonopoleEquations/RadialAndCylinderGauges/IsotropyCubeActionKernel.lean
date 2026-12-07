import Mathlib
import MonopoleEquations.RadialAndCylinderGauges.UnitNormExponentialForm
import MonopoleEquations.RadialAndCylinderGauges.ExponentParityBounds
open scoped Quaternion ContDiff
noncomputable section
namespace MonopoleEquations
namespace IsotropyCubeCriterion
open PlanarFieldEquations

lemma typeIsotropy_mem_unitary (y : Fin 4 → ℝ) : typeIsotropy y ∈ unitary (GaugeAmbientAlgebra 2 2) :=
  Submonoid.mul_mem _ (torusExp_mem_unitary y _) (Unitary.star_mem imaginaryUnitGauge_mem_unitary)

lemma centralInvolution_mem_unitary : centralInvolution ∈ unitary (GaugeAmbientAlgebra 2 2) := by
  rw [mem_unitary_gaugeAmbientAlgebra_iff]
  refine ⟨fun i => ?_, fun k => ?_⟩
  · fin_cases i <;> simp [centralInvolution, centralElement, Quaternion.normSq_def']
  · fin_cases k <;> simp [centralInvolution, centralElement]

lemma typeIsotropy_pow_three_mul_centralInvolution_eq (y : Fin 4 → ℝ) : typeIsotropy y ^ 3 * centralInvolution =
    (![-quaternionExpJ (3 * (Real.pi * y 0 - Real.pi / 2)), quaternionExpJ (3 * (Real.pi * y 1 - Real.pi / 2))],
    ![Complex.exp (3 * (Real.pi * y 2 * Complex.I)), Complex.exp (3 * (Real.pi * y 3 * Complex.I))]) := by
  rw [typeIsotropy_pow_three_eq]
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
  · fin_cases i <;> simp [centralInvolution, centralElement]
  · fin_cases k <;> simp [centralInvolution, centralElement]

lemma mk_eq_centralElement_iff (a0 a1 : ℍ) (c2 c3 : ℂ) (e1 e2 : ℝ) :
    ((![a0, a1], ![c2, c3]) : GaugeAmbientAlgebra 2 2) = centralElement ![e1, e2] ![(e1 : ℂ), (e1 : ℂ)] ↔
      a0 = e1 ∧ a1 = e2 ∧ c2 = e1 ∧ c3 = e1 := by
  simp [centralElement, Prod.ext_iff, funext_iff, Fin.forall_fin_two, and_assoc]

lemma exists_isSign_quaternionExpJ_eq_iff {t : ℝ} (ht : |t| ≤ 1 / 2) :
    (∃ e2 : ℝ, IsSign e2 ∧ quaternionExpJ (3 * (Real.pi * t - Real.pi / 2)) = (e2 : ℍ)) ↔
      (t = 1 / 6 ∨ t = -1 / 2 ∨ t = -1 / 6 ∨ t = 1 / 2) := by
  constructor
  · rintro ⟨e2, -, h⟩
    rcases (quaternionExpJ_three_mul_eq_ofReal_iff ht e2).1 h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact ⟨-1, Or.inr rfl, (quaternionExpJ_three_mul_eq_ofReal_iff ht _).2 (Or.inr (Or.inr (Or.inl ⟨h, rfl⟩)))⟩
    · exact ⟨-1, Or.inr rfl, (quaternionExpJ_three_mul_eq_ofReal_iff ht _).2 (Or.inl ⟨h, rfl⟩)⟩
    · exact ⟨1, Or.inl rfl, (quaternionExpJ_three_mul_eq_ofReal_iff ht _).2 (Or.inr (Or.inl ⟨h, rfl⟩))⟩
    · exact ⟨1, Or.inl rfl, (quaternionExpJ_three_mul_eq_ofReal_iff ht _).2 (Or.inr (Or.inr (Or.inr ⟨h, rfl⟩)))⟩

lemma exists_isSign_neg_quaternionExpJ_and_cexp_eq_iff {t : ℝ} (ht : |t| ≤ 1 / 2) (u v : ℝ) :
    (∃ e1 : ℝ, IsSign e1 ∧ -quaternionExpJ (3 * (Real.pi * t - Real.pi / 2)) = (e1 : ℍ) ∧
      Complex.exp (3 * (Real.pi * u * Complex.I)) = (e1 : ℂ) ∧
      Complex.exp (3 * (Real.pi * v * Complex.I)) = (e1 : ℂ)) ↔
    (((t = 1 / 6 ∨ t = -1 / 2) ∧ ∃ k l : ℤ, u = 2 * k / 3 ∧ v = 2 * l / 3) ∨
     ((t = -1 / 6 ∨ t = 1 / 2) ∧ ∃ k l : ℤ, u = 1 / 3 + 2 * k / 3 ∧ v = 1 / 3 + 2 * l / 3)) := by
  constructor
  · rintro ⟨e1, -, h0, h2, h3⟩
    have h0' : quaternionExpJ (3 * (Real.pi * t - Real.pi / 2)) = ((-e1 : ℝ) : ℍ) := by
      rw [Quaternion.coe_neg, ← h0, neg_neg]
    rcases (quaternionExpJ_three_mul_eq_ofReal_iff ht _).1 h0' with ⟨hy, he⟩ | ⟨hy, he⟩ | ⟨hy, he⟩ | ⟨hy, he⟩
    · have e : e1 = 1 := by linarith
      rw [e, Complex.ofReal_one] at h2 h3
      obtain ⟨k, hk⟩ := (cexp_three_mul_pi_mul_I_eq_one_iff u).1 h2
      obtain ⟨l, hl⟩ := (cexp_three_mul_pi_mul_I_eq_one_iff v).1 h3
      exact Or.inl ⟨Or.inr hy, k, l, hk, hl⟩
    · have e : e1 = -1 := by linarith
      rw [e, Complex.ofReal_neg, Complex.ofReal_one] at h2 h3
      obtain ⟨k, hk⟩ := (cexp_three_mul_pi_mul_I_eq_neg_one_iff u).1 h2
      obtain ⟨l, hl⟩ := (cexp_three_mul_pi_mul_I_eq_neg_one_iff v).1 h3
      exact Or.inr ⟨Or.inl hy, k, l, hk, hl⟩
    · have e : e1 = 1 := by linarith
      rw [e, Complex.ofReal_one] at h2 h3
      obtain ⟨k, hk⟩ := (cexp_three_mul_pi_mul_I_eq_one_iff u).1 h2
      obtain ⟨l, hl⟩ := (cexp_three_mul_pi_mul_I_eq_one_iff v).1 h3
      exact Or.inl ⟨Or.inl hy, k, l, hk, hl⟩
    · have e : e1 = -1 := by linarith
      rw [e, Complex.ofReal_neg, Complex.ofReal_one] at h2 h3
      obtain ⟨k, hk⟩ := (cexp_three_mul_pi_mul_I_eq_neg_one_iff u).1 h2
      obtain ⟨l, hl⟩ := (cexp_three_mul_pi_mul_I_eq_neg_one_iff v).1 h3
      exact Or.inr ⟨Or.inr hy, k, l, hk, hl⟩
  · rintro (⟨hy, k, l, hk, hl⟩ | ⟨hy, k, l, hk, hl⟩)
    · have h0 : quaternionExpJ (3 * (Real.pi * t - Real.pi / 2)) = ((-1 : ℝ) : ℍ) := by
        rcases hy with hy | hy
        · exact (quaternionExpJ_three_mul_eq_ofReal_iff ht _).2 (Or.inr (Or.inr (Or.inl ⟨hy, rfl⟩)))
        · exact (quaternionExpJ_three_mul_eq_ofReal_iff ht _).2 (Or.inl ⟨hy, rfl⟩)
      refine ⟨1, Or.inl rfl, ?_, ?_, ?_⟩
      · rw [h0]; simp
      · rw [Complex.ofReal_one]; exact (cexp_three_mul_pi_mul_I_eq_one_iff u).2 ⟨k, hk⟩
      · rw [Complex.ofReal_one]; exact (cexp_three_mul_pi_mul_I_eq_one_iff v).2 ⟨l, hl⟩
    · have h0 : quaternionExpJ (3 * (Real.pi * t - Real.pi / 2)) = ((1 : ℝ) : ℍ) := by
        rcases hy with hy | hy
        · exact (quaternionExpJ_three_mul_eq_ofReal_iff ht _).2 (Or.inr (Or.inl ⟨hy, rfl⟩))
        · exact (quaternionExpJ_three_mul_eq_ofReal_iff ht _).2 (Or.inr (Or.inr (Or.inr ⟨hy, rfl⟩)))
      refine ⟨-1, Or.inr rfl, ?_, ?_, ?_⟩
      · rw [h0]; simp
      · rw [Complex.ofReal_neg, Complex.ofReal_one]; exact (cexp_three_mul_pi_mul_I_eq_neg_one_iff u).2 ⟨k, hk⟩
      · rw [Complex.ofReal_neg, Complex.ofReal_one]; exact (cexp_three_mul_pi_mul_I_eq_neg_one_iff v).2 ⟨l, hl⟩

lemma typeIsotropy_pow_three_mul_mem_actionKernel_iff (hK : BifundamentalDoubletFirstRepKernel) (y : Fin 4 → ℝ) (hA : InAlcove y) : typeIsotropy y ^ 3 * centralInvolution ∈ actionKernel ↔ y ∈ allTypes := by
  have hu : typeIsotropy y ^ 3 * centralInvolution ∈ unitary (GaugeAmbientAlgebra 2 2) :=
    Submonoid.mul_mem _ (Submonoid.pow_mem _ (typeIsotropy_mem_unitary y) 3) centralInvolution_mem_unitary
  show (_ ∈ unitary (GaugeAmbientAlgebra 2 2) ∧ bifundamentalDoubletFirstRep.groupAction _ = 1) ↔ _
  rw [and_iff_right hu, hK _ hu, typeIsotropy_pow_three_mul_centralInvolution_eq]
  simp only [mk_eq_centralElement_iff]
  have h0 := exists_isSign_neg_quaternionExpJ_and_cexp_eq_iff hA.1 (y 2) (y 3)
  have h1 := exists_isSign_quaternionExpJ_eq_iff hA.2
  constructor
  · rintro ⟨e1, e2, s1, s2, a, b, c, d⟩
    exact ⟨h0.1 ⟨e1, s1, a, c, d⟩, h1.1 ⟨e2, s2, b⟩⟩
  · rintro ⟨ha, hb⟩
    obtain ⟨e1, s1, a, c, d⟩ := h0.2 ha
    obtain ⟨e2, s2, b⟩ := h1.2 hb
    exact ⟨e1, e2, s1, s2, a, b, c, d⟩

end IsotropyCubeCriterion
end MonopoleEquations
