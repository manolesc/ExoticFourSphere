import MonopoleEquations.WeightedAnalysis.ModelCoefficientProperties
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace HolonomyCentralizer
open PlanarFieldEquations GaugeAlgebraBracketFormulas

theorem quaternionExpJ_mul (x y : ℝ) : quaternionExpJ x * quaternionExpJ y = quaternionExpJ (x + y) := by
  ext <;> simp [quaternionExpJ, Real.cos_add, Real.sin_add] <;> ring

theorem imaginaryUnits_one_mul_quaternionExpJ (x : ℝ) : imaginaryUnits 1 * quaternionExpJ x = quaternionExpJ (x + Real.pi / 2) := by
  ext <;> simp [quaternionExpJ, imaginaryUnits, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

theorem adjointAction_apply_inl_of_fst_eq_quaternionExpJ {g : GaugeAmbientAlgebra 2 2} {α : Fin 2 → ℝ} (h1 : ∀ a, g.1 a = quaternionExpJ (α a)) (ξ : GaugeAlgebra) (a : Fin 2) :
    InfinitesimalGaugeAlgebra.adjointAction g ξ (.inl (a, 0)) = Real.cos (2 * α a) * ξ (.inl (a, 0)) + Real.sin (2 * α a) * ξ (.inl (a, 2)) ∧
    InfinitesimalGaugeAlgebra.adjointAction g ξ (.inl (a, 1)) = ξ (.inl (a, 1)) ∧
    InfinitesimalGaugeAlgebra.adjointAction g ξ (.inl (a, 2)) = -Real.sin (2 * α a) * ξ (.inl (a, 0)) + Real.cos (2 * α a) * ξ (.inl (a, 2)) := by
  rw [InfinitesimalGaugeAlgebra.adjointAction_inl, InfinitesimalGaugeAlgebra.adjointAction_inl, InfinitesimalGaugeAlgebra.adjointAction_inl, h1]
  have hc := Real.cos_sq_add_sin_sq (α a)
  rw [Real.cos_two_mul, Real.sin_two_mul]
  refine ⟨?_, ?_, ?_⟩ <;> simp [conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three, quaternionExpJ]
  · linear_combination (-ξ (.inl (a, 0))) * hc
  · linear_combination ξ (.inl (a, 1)) * hc
  · linear_combination (-ξ (.inl (a, 2))) * hc

theorem adjointAction_apply_inr_of_norm_snd_eq_one {g : GaugeAmbientAlgebra 2 2} (h2 : ∀ b, ‖g.2 b‖ = 1) (ξ : GaugeAlgebra) (b : Fin 2) :
    InfinitesimalGaugeAlgebra.adjointAction g ξ (.inr b) = ξ (.inr b) := by
  rw [InfinitesimalGaugeAlgebra.adjointAction_inr, h2]; ring

def quaternionFactorCoords (y : Fin 4 → ℝ) : Fin 2 → ℝ := ![y 0, y 1]

theorem torusExp_fst (y : Fin 4 → ℝ) (θ : ℝ) (a : Fin 2) : (torusExp y θ).1 a = quaternionExpJ (θ * quaternionFactorCoords y a) := by
  fin_cases a <;> rfl

theorem norm_torusExp_snd (y : Fin 4 → ℝ) (θ : ℝ) (b : Fin 2) : ‖(torusExp y θ).2 b‖ = 1 := by
  fin_cases b <;> simp [torusExp] <;> [rw [show (θ : ℂ) * (y 2 : ℂ) = ((θ * y 2 : ℝ) : ℂ) by push_cast; ring];
    rw [show (θ : ℂ) * (y 3 : ℂ) = ((θ * y 3 : ℝ) : ℂ) by push_cast; ring]] <;>
    exact Complex.norm_exp_ofReal_mul_I _

theorem imaginaryUnitGauge_mul_torusExp_fst (y : Fin 4 → ℝ) (θ : ℝ) (a : Fin 2) :
    (imaginaryUnitGauge * torusExp y θ).1 a = quaternionExpJ (θ * quaternionFactorCoords y a + Real.pi / 2) := by
  rw [Prod.fst_mul, Pi.mul_apply, torusExp_fst, ← imaginaryUnits_one_mul_quaternionExpJ]
  fin_cases a <;> rfl

theorem norm_imaginaryUnitGauge_mul_torusExp_snd (y : Fin 4 → ℝ) (θ : ℝ) (b : Fin 2) : ‖(imaginaryUnitGauge * torusExp y θ).2 b‖ = 1 := by
  rw [Prod.snd_mul, Pi.mul_apply, show imaginaryUnitGauge.2 b = 1 from rfl, one_mul, norm_torusExp_snd]

theorem adjointAction_holonomy_apply_inl (y : Fin 4 → ℝ) (ξ : GaugeAlgebra) (a : Fin 2) :
    InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp y Real.pi) ξ (.inl (a, 0)) = -Real.cos (2 * Real.pi * quaternionFactorCoords y a) * ξ (.inl (a, 0)) -
      Real.sin (2 * Real.pi * quaternionFactorCoords y a) * ξ (.inl (a, 2)) ∧
    InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp y Real.pi) ξ (.inl (a, 1)) = ξ (.inl (a, 1)) ∧
    InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp y Real.pi) ξ (.inl (a, 2)) = Real.sin (2 * Real.pi * quaternionFactorCoords y a) * ξ (.inl (a, 0)) -
      Real.cos (2 * Real.pi * quaternionFactorCoords y a) * ξ (.inl (a, 2)) := by
  obtain ⟨h0, h1, h2⟩ := adjointAction_apply_inl_of_fst_eq_quaternionExpJ (α := fun a => Real.pi * quaternionFactorCoords y a + Real.pi / 2) (imaginaryUnitGauge_mul_torusExp_fst y Real.pi) ξ a
  have e : 2 * (Real.pi * quaternionFactorCoords y a + Real.pi / 2) = 2 * Real.pi * quaternionFactorCoords y a + Real.pi := by ring
  simp only [e, Real.cos_add_pi, Real.sin_add_pi] at h0 h2
  refine ⟨by rw [h0]; ring, h1, by rw [h2]; ring⟩

theorem adjointAction_holonomy_apply_inr (y : Fin 4 → ℝ) (ξ : GaugeAlgebra) (b : Fin 2) :
    InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp y Real.pi) ξ (.inr b) = ξ (.inr b) := adjointAction_apply_inr_of_norm_snd_eq_one (norm_imaginaryUnitGauge_mul_torusExp_snd y Real.pi) ξ b

theorem gaugeAlgebra_ext {ξ η : GaugeAlgebra} (h1 : ∀ a : Fin 2, ∀ k : Fin 3, ξ (.inl (a, k)) = η (.inl (a, k)))
    (h2 : ∀ b : Fin 2, ξ (.inr b) = η (.inr b)) : ξ = η := by
  ext (⟨a, k⟩ | b)
  · exact h1 a k
  · exact h2 b

theorem adjointAction_holonomy_eq_self_iff (y : Fin 4 → ℝ) (ξ : GaugeAlgebra) : InfinitesimalGaugeAlgebra.adjointAction (imaginaryUnitGauge * torusExp y Real.pi) ξ = ξ ↔
    ∀ a : Fin 2, -Real.cos (2 * Real.pi * quaternionFactorCoords y a) * ξ (.inl (a, 0)) -
      Real.sin (2 * Real.pi * quaternionFactorCoords y a) * ξ (.inl (a, 2)) = ξ (.inl (a, 0)) ∧
      Real.sin (2 * Real.pi * quaternionFactorCoords y a) * ξ (.inl (a, 0)) -
      Real.cos (2 * Real.pi * quaternionFactorCoords y a) * ξ (.inl (a, 2)) = ξ (.inl (a, 2)) := by
  constructor
  · intro h a
    obtain ⟨h0, -, h2⟩ := adjointAction_holonomy_apply_inl y ξ a
    rw [← h0, ← h2, h]; exact ⟨rfl, rfl⟩
  · intro h
    refine gaugeAlgebra_ext (fun a k => ?_) (fun b => adjointAction_holonomy_apply_inr y ξ b)
    obtain ⟨h0, h1, h2⟩ := adjointAction_holonomy_apply_inl y ξ a
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · exact h0.trans (h a).1
    · exact h1
    · exact h2.trans (h a).2

theorem torusVector_apply_inl (d : Fin 4 → ℝ) (a : Fin 2) (k : Fin 3) :
    torusVector d (.inl (a, k)) = if k = 1 then quaternionFactorCoords d a else 0 := by
  fin_cases a <;> fin_cases k <;> simp [torusVector, InfinitesimalGaugeAlgebra.basisVector, quaternionFactorCoords]

theorem bracket_torusVector_apply_inl (d : Fin 4 → ℝ) (ξ : GaugeAlgebra) (a : Fin 2) :
    InfinitesimalGaugeAlgebra.bracket (torusVector d) ξ (.inl (a, 0)) = 2 * (quaternionFactorCoords d a * ξ (.inl (a, 2))) ∧
    InfinitesimalGaugeAlgebra.bracket (torusVector d) ξ (.inl (a, 1)) = 0 ∧
    InfinitesimalGaugeAlgebra.bracket (torusVector d) ξ (.inl (a, 2)) = -(2 * (quaternionFactorCoords d a * ξ (.inl (a, 0)))) := by
  simp only [InfinitesimalGaugeAlgebra.bracket_inl, torusVector_apply_inl, cross_apply]
  refine ⟨?_, ?_, ?_⟩ <;> simp

theorem bracket_torusVector_eq_zero_iff (d : Fin 4 → ℝ) (ξ : GaugeAlgebra) : InfinitesimalGaugeAlgebra.bracket (torusVector d) ξ = 0 ↔
    ∀ a : Fin 2, quaternionFactorCoords d a * ξ (.inl (a, 2)) = 0 ∧ quaternionFactorCoords d a * ξ (.inl (a, 0)) = 0 := by
  constructor
  · intro h a
    obtain ⟨h0, -, h2⟩ := bracket_torusVector_apply_inl d ξ a
    rw [h] at h0 h2
    have z : ∀ α, (0 : GaugeAlgebra) α = 0 := fun _ => rfl
    rw [z] at h0 h2
    constructor <;> linarith
  · intro h
    refine gaugeAlgebra_ext (fun a k => ?_) (fun b => by rw [InfinitesimalGaugeAlgebra.bracket_inr]; rfl)
    obtain ⟨h0, h1, h2⟩ := bracket_torusVector_apply_inl d ξ a
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · rw [h0, (h a).1]; simp
    · rw [h1]; rfl
    · rw [h2, (h a).2]; simp

theorem cos_eq_neg_one_and_sin_eq_zero_of_two_mul_odd {y : ℝ} {n : ℤ} (h : 2 * y = 2 * n + 1) :
    Real.cos (2 * Real.pi * y) = -1 ∧ Real.sin (2 * Real.pi * y) = 0 := by
  have e : 2 * Real.pi * y = Real.pi + (n : ℝ) * (2 * Real.pi) := by
    have : y = n + 1 / 2 := by linarith
    rw [this]; ring
  rw [e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  simp

theorem cos_nonneg_of_half_le_dist_odd {y : ℝ} (h : ∀ n : ℤ, 2 * y = 2 * n + 1 ∨ 1 / 2 ≤ |2 * y - (2 * n + 1)|)
    (hno : ∀ n : ℤ, 2 * y ≠ 2 * n + 1) : 0 ≤ Real.cos (2 * Real.pi * y) := by
  set m := round y
  have hm : |y - m| ≤ 1 / 2 := abs_sub_round y
  have h1 := (h m).resolve_left (hno m)
  have h2 := (h (m - 1)).resolve_left (hno (m - 1))
  push_cast at h2
  have e : 2 * Real.pi * y = 2 * Real.pi * (y - m) + (m : ℝ) * (2 * Real.pi) := by ring
  rw [e, Real.cos_add_int_mul_two_pi]
  have hb : |y - m| ≤ 1 / 4 := by
    rw [abs_le] at hm ⊢
    constructor
    · by_contra hc
      push Not at hc
      have : |2 * y - (2 * ((m : ℝ) - 1) + 1)| < 1 / 2 := by rw [abs_lt]; constructor <;> linarith
      linarith
    · by_contra hc
      push Not at hc
      have : |2 * y - (2 * (m : ℝ) + 1)| < 1 / 2 := by rw [abs_lt]; constructor <;> linarith
      linarith
  rw [abs_le] at hb
  apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> nlinarith [Real.pi_pos]

def AdFixedPointEquations (c s x0 x2 : ℝ) : Prop := -c * x0 - s * x2 = x0 ∧ s * x0 - c * x2 = x2

theorem adFixedPointEquations_iff_of_cos_nonneg {c s x0 x2 : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hc : 0 ≤ c) :
    AdFixedPointEquations c s x0 x2 ↔ x0 = 0 ∧ x2 = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    have e0 : (2 + 2 * c) * x0 = 0 := by linear_combination (-(1 + c)) * h1 + s * h2 - x0 * hcs
    have e2 : (2 + 2 * c) * x2 = 0 := by linear_combination (-s) * h1 - (1 + c) * h2 - x2 * hcs
    have hp : (2 + 2 * c) ≠ 0 := by linarith
    exact ⟨(mul_eq_zero.1 e0).resolve_left hp, (mul_eq_zero.1 e2).resolve_left hp⟩
  · rintro ⟨rfl, rfl⟩
    simp [AdFixedPointEquations]

theorem fixedPointResidual_sq_add_sq_eq {c s x0 x2 : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (-c * x0 - s * x2 - x0) ^ 2 + (s * x0 - c * x2 - x2) ^ 2 = (2 + 2 * c) * (x0 ^ 2 + x2 ^ 2) := by
  linear_combination (x0 ^ 2 + x2 ^ 2) * hcs

theorem adFixedPointEquations_and_commute_iff_of_interpolate {y0 y1 b x0 x2 : ℝ}
    (hcen : ∀ n : ℤ, 2 * (y0 + b * (y1 - y0)) = 2 * n + 1 → y1 = y0)
    (hroot : ∀ n : ℤ, 2 * (y0 + b * (y1 - y0)) = 2 * n + 1 ∨ 1 / 2 ≤ |2 * (y0 + b * (y1 - y0)) - (2 * n + 1)|) :
    (AdFixedPointEquations (Real.cos (2 * Real.pi * y0)) (Real.sin (2 * Real.pi * y0)) x0 x2 ∧
      ((y1 - y0) * x2 = 0 ∧ (y1 - y0) * x0 = 0)) ↔
    AdFixedPointEquations (Real.cos (2 * Real.pi * (y0 + b * (y1 - y0)))) (Real.sin (2 * Real.pi * (y0 + b * (y1 - y0)))) x0 x2 := by
  by_cases hodd : ∃ n : ℤ, 2 * (y0 + b * (y1 - y0)) = 2 * n + 1
  · obtain ⟨n, hn⟩ := hodd
    have e := hcen n hn
    rw [e, sub_self, mul_zero, add_zero]
    simp
  · push Not at hodd
    have hc := cos_nonneg_of_half_le_dist_odd hroot hodd
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * (y0 + b * (y1 - y0)))
    rw [adFixedPointEquations_iff_of_cos_nonneg hcs hc]
    by_cases hd : y1 - y0 = 0
    · have e : y1 = y0 := by linarith
      have hcs0 := Real.cos_sq_add_sin_sq (2 * Real.pi * y0)
      subst e
      simp only [sub_self, mul_zero, add_zero, zero_mul] at hc ⊢
      rw [adFixedPointEquations_iff_of_cos_nonneg hcs0 hc]
      simp
    · constructor
      · rintro ⟨-, h2, h0⟩
        exact ⟨(mul_eq_zero.1 h0).resolve_left hd, (mul_eq_zero.1 h2).resolve_left hd⟩
      · rintro ⟨rfl, rfl⟩
        simp [AdFixedPointEquations]

theorem sq_add_sq_le_sq_reflection_sub_self {y x0 x2 : ℝ}
    (hroot : ∀ n : ℤ, 2 * y = 2 * n + 1 ∨ 1 / 2 ≤ |2 * y - (2 * n + 1)|)
    (hodd : (∃ n : ℤ, 2 * y = 2 * n + 1) → x0 = 0 ∧ x2 = 0) :
    x0 ^ 2 + x2 ^ 2 ≤ (-Real.cos (2 * Real.pi * y) * x0 - Real.sin (2 * Real.pi * y) * x2 - x0) ^ 2 +
      (Real.sin (2 * Real.pi * y) * x0 - Real.cos (2 * Real.pi * y) * x2 - x2) ^ 2 := by
  rw [fixedPointResidual_sq_add_sq_eq (Real.cos_sq_add_sin_sq _)]
  by_cases ho : ∃ n : ℤ, 2 * y = 2 * n + 1
  · obtain ⟨rfl, rfl⟩ := hodd ho
    simp
  · push Not at ho
    have hc := cos_nonneg_of_half_le_dist_odd hroot ho
    nlinarith [sq_nonneg x0, sq_nonneg x2]

end HolonomyCentralizer
end MonopoleEquations
