import FourManifoldQuotient.CellHolonomy.FiveTupleWords

namespace FourManifoldQuotient
namespace FaceTwoFiveTube

variable {G : Type} [Group G]

theorem eq_of_eq_mul_mul_of_mul_mul_eq {u u' : G} (e : u = u') {A B : G} (p s : G) (hA : A = p * u * s)
    (hB : p * u' * s = B) : A = B := by rw [hA, e, hB]

section
variable (a b x1 x2 x3 : G)
  (r1 : a * x1 * a⁻¹ = x2⁻¹ * x1 * x2)
  (r2 : a * x2 * a⁻¹ = x2⁻¹ * x1⁻¹ * x2 * x1 * x2)
  (r3 : a * x3 * a⁻¹ = x3)
  (r5 : b * x2 * b⁻¹ = x3⁻¹ * x2 * x3)
  (r6 : b * x3 * b⁻¹ = x3⁻¹ * x2⁻¹ * x3 * x2 * x3)
include r1 r2 r3 r5 r6

theorem conj_betaWord_eq : x3 * (b * x2 * a * x3 * a⁻¹) * x3⁻¹ = x2 * x3 * b := by
  have e2 : b * x2 = x3⁻¹ * x2 * x3 * b := by rw [← r5]; group
  refine eq_of_eq_mul_mul_of_mul_mul_eq r3 (x3 * b * x2) x3⁻¹ (by group) ?_
  exact eq_of_eq_mul_mul_of_mul_mul_eq e2 x3 1 (by group) (by group)

theorem conj_conj_x3_inv_eq : b * (x2 * x3⁻¹ * x2⁻¹) * b⁻¹ = x3⁻¹ := by
  calc b * (x2 * x3⁻¹ * x2⁻¹) * b⁻¹ = (b * x2 * b⁻¹) * (b * x3 * b⁻¹)⁻¹ * (b * x2 * b⁻¹)⁻¹ := by
        group
    _ = x3⁻¹ := by rw [r5, r6]; group

theorem conj_muWord_eq : x3 * (b * x2 * a * x3⁻¹ * a⁻¹ * x2⁻¹ * b⁻¹ * x2 * a * x3 * a⁻¹) * x3⁻¹ = x2 := by
  have e1 : a * x3⁻¹ * a⁻¹ = x3⁻¹ := by
    calc a * x3⁻¹ * a⁻¹ = (a * x3 * a⁻¹)⁻¹ := by group
      _ = x3⁻¹ := by rw [r3]
  refine eq_of_eq_mul_mul_of_mul_mul_eq e1 (x3 * b * x2) (x2⁻¹ * b⁻¹ * x2 * a * x3 * a⁻¹ * x3⁻¹) (by group) ?_
  refine eq_of_eq_mul_mul_of_mul_mul_eq r3 (x3 * b * x2 * x3⁻¹ * x2⁻¹ * b⁻¹ * x2) x3⁻¹ (by group) ?_
  exact eq_of_eq_mul_mul_of_mul_mul_eq (conj_conj_x3_inv_eq a b x1 x2 x3 r1 r2 r3 r5 r6) x3 x2 (by group) (by group)

theorem conj_alphaWord_eq : x3 * (a * x3⁻¹ * x1⁻¹ * a⁻¹ * x2⁻¹ * a⁻¹ * b⁻¹) * x3⁻¹ =
    x2 * x3 * b * x2 * b⁻¹ * x3⁻¹ * x2⁻¹ * a⁻¹ * x2⁻¹ * x1⁻¹ * b⁻¹ * x3⁻¹ * x2⁻¹ := by
  have e1 : a * x3⁻¹ * a⁻¹ = x3⁻¹ := by
    calc a * x3⁻¹ * a⁻¹ = (a * x3 * a⁻¹)⁻¹ := by group
      _ = x3⁻¹ := by rw [r3]
  have e2 : a * x1⁻¹ * a⁻¹ = x2⁻¹ * x1⁻¹ * x2 := by
    calc a * x1⁻¹ * a⁻¹ = (a * x1 * a⁻¹)⁻¹ := by group
      _ = x2⁻¹ * x1⁻¹ * x2 := by rw [r1]; group
  have e3 : b⁻¹ * x3⁻¹ * b = x2 * x3⁻¹ * x2⁻¹ := by
    have := conj_conj_x3_inv_eq a b x1 x2 x3 r1 r2 r3 r5 r6
    calc b⁻¹ * x3⁻¹ * b = b⁻¹ * (b * (x2 * x3⁻¹ * x2⁻¹) * b⁻¹) * b := by rw [this]
      _ = x2 * x3⁻¹ * x2⁻¹ := by group
  have hA2 : a * (x1 * x2 * x1⁻¹) * a⁻¹ = x2 := by
    calc a * (x1 * x2 * x1⁻¹) * a⁻¹ = (a * x1 * a⁻¹) * (a * x2 * a⁻¹) * (a * x1 * a⁻¹)⁻¹ := by
          group
      _ = x2 := by rw [r1, r2]; group
  have e4 : a⁻¹ * (x2 * x3⁻¹ * x2⁻¹) * a = x1 * x2 * x1⁻¹ * x3⁻¹ * (x1 * x2 * x1⁻¹)⁻¹ := by
    calc a⁻¹ * (x2 * x3⁻¹ * x2⁻¹) * a
        = a⁻¹ * ((a * (x1 * x2 * x1⁻¹) * a⁻¹) * (a * x3 * a⁻¹)⁻¹ *
            (a * (x1 * x2 * x1⁻¹) * a⁻¹)⁻¹) * a := by rw [hA2, r3]
      _ = _ := by group
  have hL : x3 * (a * x3⁻¹ * x1⁻¹ * a⁻¹ * x2⁻¹ * a⁻¹ * b⁻¹) * x3⁻¹ =
      x1⁻¹ * x3⁻¹ * x1 * x2⁻¹ * x1⁻¹ * a⁻¹ * b⁻¹ := by
    refine eq_of_eq_mul_mul_of_mul_mul_eq e1 x3 (a * x1⁻¹ * a⁻¹ * x2⁻¹ * a⁻¹ * b⁻¹ * x3⁻¹) (by group) ?_
    refine eq_of_eq_mul_mul_of_mul_mul_eq e2 1 (x2⁻¹ * a⁻¹ * b⁻¹ * x3⁻¹) (by group) ?_
    refine eq_of_eq_mul_mul_of_mul_mul_eq e3 (x2⁻¹ * x1⁻¹ * a⁻¹) b⁻¹ (by group) ?_
    exact eq_of_eq_mul_mul_of_mul_mul_eq e4 (x2⁻¹ * x1⁻¹) (a⁻¹ * b⁻¹) (by group) (by group)
  have f2 : a⁻¹ * (x2⁻¹ * x1⁻¹) * a = x2⁻¹ * x1⁻¹ := by
    have h12 : a * (x1 * x2) * a⁻¹ = x1 * x2 := by
      calc a * (x1 * x2) * a⁻¹ = (a * x1 * a⁻¹) * (a * x2 * a⁻¹) := by group
        _ = x1 * x2 := by rw [r1, r2]; group
    calc a⁻¹ * (x2⁻¹ * x1⁻¹) * a = a⁻¹ * (a * (x1 * x2) * a⁻¹)⁻¹ * a := by rw [h12]; group
      _ = x2⁻¹ * x1⁻¹ := by group
  have f3 : b⁻¹ * (x3⁻¹ * x2⁻¹) * b = x3⁻¹ * x2⁻¹ := by
    have h23 : b * (x2 * x3) * b⁻¹ = x2 * x3 := by
      calc b * (x2 * x3) * b⁻¹ = (b * x2 * b⁻¹) * (b * x3 * b⁻¹) := by group
        _ = x2 * x3 := by rw [r5, r6]; group
    calc b⁻¹ * (x3⁻¹ * x2⁻¹) * b = b⁻¹ * (b * (x2 * x3) * b⁻¹)⁻¹ * b := by rw [h23]; group
      _ = x3⁻¹ * x2⁻¹ := by group
  have f4 : a⁻¹ * (x3⁻¹ * x2⁻¹) * a = x3⁻¹ * (x1 * x2 * x1⁻¹)⁻¹ := by
    calc a⁻¹ * (x3⁻¹ * x2⁻¹) * a
        = a⁻¹ * ((a * x3 * a⁻¹)⁻¹ * (a * (x1 * x2 * x1⁻¹) * a⁻¹)⁻¹) * a := by rw [hA2, r3]
      _ = _ := by group
  rw [hL]; symm
  refine eq_of_eq_mul_mul_of_mul_mul_eq r5 (x2 * x3) (x3⁻¹ * x2⁻¹ * a⁻¹ * x2⁻¹ * x1⁻¹ * b⁻¹ * x3⁻¹ * x2⁻¹) (by group) ?_
  refine eq_of_eq_mul_mul_of_mul_mul_eq f2 x2 (a⁻¹ * b⁻¹ * x3⁻¹ * x2⁻¹) (by group) ?_
  refine eq_of_eq_mul_mul_of_mul_mul_eq f3 (x1⁻¹ * a⁻¹) b⁻¹ (by group) ?_
  exact eq_of_eq_mul_mul_of_mul_mul_eq f4 x1⁻¹ (a⁻¹ * b⁻¹) (by group) (by group)

end

end FaceTwoFiveTube
end FourManifoldQuotient
