import Mathlib
namespace MonopoleEquations
namespace MidRegionPositivity

theorem two_mul_mul_le_of_sq_le_mul (q s Y M C3 X c0 : ℝ) (hq : 0 ≤ q) (hs : 0 ≤ s) (hY : 0 ≤ Y) (hM : 0 ≤ M) (hX : 0 ≤ X)
    (hC3 : 0 ≤ C3) (hc0 : 0 < c0) (hsYM : s ^ 2 ≤ Y * M) (hMX : M ≤ C3 * X) :
    2 * q * s ≤ c0 / 2 * Y + 2 * q ^ 2 * C3 * X / c0 := by
  set a := c0 / 2 * Y with ha
  set b := 2 * q ^ 2 * C3 * X / c0 with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hab : a * b = q ^ 2 * (Y * (C3 * X)) := by rw [ha, hb]; field_simp; try ring
  have e1 : q ^ 2 * s ^ 2 ≤ q ^ 2 * (Y * M) := mul_le_mul_of_nonneg_left hsYM (sq_nonneg q)
  have e2 : q ^ 2 * (Y * M) ≤ q ^ 2 * (Y * (C3 * X)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMX hY) (sq_nonneg q)
  have h1 : (2 * q * s) ^ 2 ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h1

theorem neg_mul_le_mul_of_abs_le (P l B C X : ℝ) (hP : |P| ≤ B) (hl : |l| ≤ C * X) (hB : 0 ≤ B) :
    -(B * (C * X)) ≤ P * l := by
  have h := neg_abs_le (P * l)
  rw [abs_mul] at h
  have := mul_le_mul hP hl (abs_nonneg _) hB
  linarith

theorem quadratic_lower_bound_of_coeff_bounds (X Maa Mab Mbb la lb TU Pa Pb Paa Pab Pbb ah L CB c0 C0 C1 C2 C3 : ℝ)
    (hX : 0 ≤ X) (hMaa : 0 ≤ Maa) (hMbb : 0 ≤ Mbb) (hMbbX : Mbb ≤ C3 * X) (hMab : Mab ^ 2 ≤ Maa * Mbb)
    (hTU : X / (2 * CB) ≤ TU) (hla : |la| ≤ C1 * X) (hlb : |lb| ≤ C2 * X)
    (hPaa : c0 / ah ^ 2 ≤ Paa) (hPa : |Pa| ≤ C0 / ah) (hPb : |Pb| ≤ C0 / L) (hPab : |Pab| ≤ C0 / (L * ah))
    (hPbb : |Pbb| ≤ C0 / L) (hah : 0 < ah) (hL : 0 < L) (hc0 : 0 < c0) (hCB : 0 < CB) (hC0 : 0 ≤ C0)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3)
    (s1 : C0 * C1 / ah ≤ 1 / (16 * CB)) (s2 : C0 * C2 / L ≤ 1 / (16 * CB)) (s3 : C0 * C3 / L ≤ 1 / (16 * CB))
    (s4 : 2 * (C0 / L) ^ 2 * C3 / c0 ≤ 1 / (16 * CB)) :
    X / (4 * CB) + c0 / 2 * (Maa / ah ^ 2) ≤ TU + Pa * la + Pb * lb + Paa * Maa + 2 * Pab * Mab + Pbb * Mbb := by
  have hx16 : ∀ r : ℝ, r ≤ 1 / (16 * CB) → r * X ≤ X / (16 * CB) := by
    intro r hr
    have := mul_le_mul_of_nonneg_right hr hX
    rw [one_div, ← div_eq_inv_mul] at this
    linarith
  have t1 : -(X / (16 * CB)) ≤ Pa * la := by
    have := neg_mul_le_mul_of_abs_le Pa la (C0 / ah) C1 X hPa hla (by positivity)
    have h2 := hx16 _ s1
    have e : C0 / ah * (C1 * X) = C0 * C1 / ah * X := by ring
    linarith
  have t2 : -(X / (16 * CB)) ≤ Pb * lb := by
    have := neg_mul_le_mul_of_abs_le Pb lb (C0 / L) C2 X hPb hlb (by positivity)
    have h2 := hx16 _ s2
    have e : C0 / L * (C2 * X) = C0 * C2 / L * X := by ring
    linarith
  have t3 : -(X / (16 * CB)) ≤ Pbb * Mbb := by
    have hM : |Mbb| ≤ C3 * X := by rw [abs_of_nonneg hMbb]; exact hMbbX
    have := neg_mul_le_mul_of_abs_le Pbb Mbb (C0 / L) C3 X hPbb hM (by positivity)
    have h2 := hx16 _ s3
    have e : C0 / L * (C3 * X) = C0 * C3 / L * X := by ring
    linarith
  have hlow : c0 * (Maa / ah ^ 2) ≤ Paa * Maa := by
    have := mul_le_mul_of_nonneg_right hPaa hMaa
    have e : c0 / ah ^ 2 * Maa = c0 * (Maa / ah ^ 2) := by ring
    linarith
  have t5 : -(c0 / 2 * (Maa / ah ^ 2) + X / (16 * CB)) ≤ 2 * Pab * Mab := by
    have hs : (|Mab| / ah) ^ 2 ≤ Maa / ah ^ 2 * Mbb := by
      rw [div_pow, sq_abs, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hMab (by positivity)
    have ha := two_mul_mul_le_of_sq_le_mul (C0 / L) (|Mab| / ah) (Maa / ah ^ 2) Mbb C3 X c0 (by positivity) (by positivity)
      (by positivity) hMbb hX hC3 hc0 hs hMbbX
    have h2 := hx16 _ s4
    have e1 : 2 * (C0 / L) ^ 2 * C3 * X / c0 = 2 * (C0 / L) ^ 2 * C3 / c0 * X := by ring
    have h3 := neg_abs_le (2 * Pab * Mab)
    rw [abs_mul, abs_mul, abs_two] at h3
    have h4 : 2 * |Pab| * |Mab| ≤ 2 * (C0 / (L * ah)) * |Mab| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPab zero_le_two) (abs_nonneg _)
    have e2 : 2 * (C0 / (L * ah)) * |Mab| = 2 * (C0 / L) * (|Mab| / ah) := by
      field_simp
    linarith
  have t6 : X / (2 * CB) = X / (4 * CB) + 4 * (X / (16 * CB)) := by field_simp; ring
  linarith

end MidRegionPositivity
end MonopoleEquations
