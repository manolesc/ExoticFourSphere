import MonopoleEquations.CuspNeckDensities.TraceSecondDerivAndProfileHypotheses
open scoped ContDiff Topology Real
open Set Filter
noncomputable section
namespace MonopoleEquations.PeriodicCosecantProfile
open MonopoleEquations.SurfaceDegenerationHypotheses

variable {sm : ℝ → ℝ}

lemma abs_sub_mul_round_div_le_half {P : ℝ} (hP : 0 < P) (x : ℝ) : |x - P * round (x / P)| ≤ P / 2 := by
  have h := abs_sub_round (x / P)
  have e : x - P * round (x / P) = P * (x / P - round (x / P)) := by field_simp
  rw [e, abs_mul, abs_of_pos hP]
  calc P * |x / P - round (x / P)| ≤ P * (1 / 2) := mul_le_mul_of_nonneg_left h hP.le
    _ = P / 2 := by ring

lemma smoothAbs_sub_mul_round_eq (hsm : IsSmoothAbs sm) {P x : ℝ} (hP : 0 < P) (k : ℤ) (hk : |x - k * P| ≤ P / 2) :
    sm (x - P * round (x / P)) = sm (x - k * P) := by
  have h0 := abs_sub_mul_round_div_le_half hP x
  set r := round (x / P) with hr
  set u := x - P * r with hu
  rw [abs_le] at hk h0
  have e1 : ((k : ℝ) - r) * P = u - (x - k * P) := by rw [hu]; ring
  have a1 : ((k : ℝ) - r) * P ≤ 1 * P := by rw [e1]; linarith
  have a2 : (-1) * P ≤ ((k : ℝ) - r) * P := by rw [e1]; linarith
  have b1 : (k : ℝ) - r ≤ 1 := le_of_mul_le_mul_right a1 hP
  have b2 : -1 ≤ (k : ℝ) - r := le_of_mul_le_mul_right a2 hP
  have c1 : k ≤ r + 1 := by
    have : (k : ℝ) ≤ r + 1 := by linarith
    exact_mod_cast this
  have c2 : r - 1 ≤ k := by
    have : (r : ℝ) - 1 ≤ k := by linarith
    exact_mod_cast this
  rcases (by omega : k = r + 1 ∨ k = r ∨ k = r - 1) with h | h | h
  · have hk' : (k : ℝ) = r + 1 := by rw [h]; push_cast; ring
    have e2 : x - (k : ℝ) * P = u - P := by rw [hk', hu]; ring
    have e3 : x - (k : ℝ) * P = -u := by rw [e2] at hk ⊢; linarith
    rw [e3, hsm.apply_neg]
  · have hk' : (k : ℝ) = r := by rw [h]
    rw [hk', hu, mul_comm]
  · have hk' : (k : ℝ) = r - 1 := by rw [h]; push_cast; ring
    have e2 : x - (k : ℝ) * P = u + P := by rw [hk', hu]; ring
    have e3 : x - (k : ℝ) * P = -u := by rw [e2] at hk ⊢; linarith
    rw [e3, hsm.apply_neg]

lemma periodicCosecantProfile_eq_of_abs_sub_le (hsm : IsSmoothAbs sm) {s P x : ℝ} (hP : 0 < P) (k : ℤ) (hk : |x - k * P| ≤ P / 2) :
    periodicCosecantProfile sm s P x = twoLogCosecantProfile (P + 2 * s)⁻¹ (sm (x - k * P) + s) := by
  unfold periodicCosecantProfile; rw [smoothAbs_sub_mul_round_eq hsm hP k hk]

lemma periodicCosecantProfile_neg (hsm : IsSmoothAbs sm) {s P : ℝ} (hP : 0 < P) (x : ℝ) : periodicCosecantProfile sm s P (-x) = periodicCosecantProfile sm s P x := by
  have h0 := abs_sub_mul_round_div_le_half hP x
  have e : -x - ((-round (x / P) : ℤ) : ℝ) * P = -(x - P * round (x / P)) := by push_cast; ring
  rw [periodicCosecantProfile_eq_of_abs_sub_le hsm hP (-round (x / P)) (by rw [e, abs_neg]; exact h0), e, hsm.apply_neg]; rfl

lemma periodicCosecantProfile_add_int_mul (hsm : IsSmoothAbs sm) {s P : ℝ} (hP : 0 < P) (x : ℝ) (j : ℤ) :
    periodicCosecantProfile sm s P (x + j * P) = periodicCosecantProfile sm s P x := by
  have e : x + j * P - ((round (x / P) + j : ℤ) : ℝ) * P = x - P * round (x / P) := by push_cast; ring
  rw [periodicCosecantProfile_eq_of_abs_sub_le hsm hP (round (x / P) + j) (by rw [e]; exact abs_sub_mul_round_div_le_half hP x), e]; rfl

lemma periodicCosecantProfile_eq_of_mem_Icc (hsm : IsSmoothAbs sm) (L : TwoLogCosecantProfileProperties) {s P x : ℝ} (hs : 0 ≤ s) (hP : 4 < P) (h1 : 1 ≤ x)
    (h2 : x ≤ P - 1) : periodicCosecantProfile sm s P x = twoLogCosecantProfile (P + 2 * s)⁻¹ (x + s) := by
  rcases le_or_gt x (P / 2) with h | h
  · rw [periodicCosecantProfile_eq_of_abs_sub_le hsm (by linarith) 0 (by rw [Int.cast_zero, zero_mul, sub_zero, abs_le]; constructor <;> linarith)]
    rw [Int.cast_zero, zero_mul, sub_zero, hsm.eq_abs_of_one_le_abs x (by rw [abs_of_pos (by linarith)]; exact h1),
      abs_of_pos (by linarith)]
  · rw [periodicCosecantProfile_eq_of_abs_sub_le hsm (by linarith) 1 (by rw [Int.cast_one, one_mul, abs_le]; constructor <;> linarith)]
    rw [Int.cast_one, one_mul, hsm.eq_abs_of_one_le_abs _ (by rw [abs_of_neg (by linarith)]; linarith),
      abs_of_neg (by linarith)]
    have := L.apply_sub_eq (P + 2 * s) (x + s) (by linarith) (by linarith)
    rw [← this]; congr 1; ring

lemma periodicCosecantProfile_eq_of_sub_int_mul_mem_Icc (hsm : IsSmoothAbs sm) (L : TwoLogCosecantProfileProperties) {s P x : ℝ} (hs : 0 ≤ s) (hP : 4 < P) (j : ℤ)
    (h1 : 1 ≤ x - j * P) (h2 : x - j * P ≤ P - 1) :
    periodicCosecantProfile sm s P x = twoLogCosecantProfile (P + 2 * s)⁻¹ (x - j * P + s) := by
  rw [← periodicCosecantProfile_eq_of_mem_Icc hsm L hs hP h1 h2, ← periodicCosecantProfile_add_int_mul hsm (by linarith) (x - j * P) j, sub_add_cancel]

lemma periodicCosecantProfile_eq_ite_of_abs_lt (hsm : IsSmoothAbs sm) (L : TwoLogCosecantProfileProperties) {s P : ℝ} (hs : 0 ≤ s) (hP : 4 < P) (x : ℝ)
    (hx : |x| < P - 1) : periodicCosecantProfile sm s P x = if |x| ≤ P / 2 then twoLogCosecantProfile (P + 2 * s)⁻¹ (sm x + s)
      else twoLogCosecantProfile (P + 2 * s)⁻¹ (|x| + s) := by
  split_ifs with h
  · rw [periodicCosecantProfile_eq_of_abs_sub_le hsm (by linarith) 0 (by rw [Int.cast_zero, zero_mul, sub_zero]; exact h), Int.cast_zero,
      zero_mul, sub_zero]
  · rw [not_le] at h
    rcases le_or_gt 0 x with h0 | h0
    · rw [abs_of_nonneg h0] at h hx ⊢
      exact periodicCosecantProfile_eq_of_mem_Icc hsm L hs hP (by linarith) hx.le
    · rw [abs_of_neg h0] at h hx ⊢
      rw [← periodicCosecantProfile_neg hsm (by linarith) x]
      exact periodicCosecantProfile_eq_of_mem_Icc hsm L hs hP (by linarith) hx.le

lemma exists_int_abs_sub_lt_or_mem_Ioo {P : ℝ} (hP : 4 < P) (x : ℝ) :
    ∃ j : ℤ, |x - j * P| < P / 2 ∨ (1 < x - j * P ∧ x - j * P < P - 1) := by
  have h0 := abs_sub_mul_round_div_le_half (by linarith : (0 : ℝ) < P) x
  set r := round (x / P)
  rcases lt_or_eq_of_le h0 with h | h
  · exact ⟨r, Or.inl (by rw [mul_comm]; exact h)⟩
  · rcases le_or_gt 0 (x - P * r) with h1 | h1
    · rw [abs_of_nonneg h1] at h
      exact ⟨r, Or.inr ⟨by rw [mul_comm]; linarith, by rw [mul_comm]; linarith⟩⟩
    · rw [abs_of_neg h1] at h
      refine ⟨r - 1, Or.inr ⟨?_, ?_⟩⟩ <;> push_cast <;> nlinarith

end MonopoleEquations.PeriodicCosecantProfile
