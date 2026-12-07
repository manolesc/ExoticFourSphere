import Mathlib
import MonopoleEquations.RadialAndCylinderGauges.AdmissibleExponentParity
noncomputable section
namespace MonopoleEquations
namespace AdmissiblePathConstruction
open PlanarFieldEquations

def unitAmplitudePath (v t : Fin 4 → ℝ) : ParameterPath := ⟨1, v, t⟩

lemma unitAmplitudePath_exponentsAt (v t : Fin 4 → ℝ) (s : ℝ) (i : Fin 4) :
    (unitAmplitudePath v t).exponentsAt s i = v i + Real.smoothTransition s * (t i - v i) := by
  simp only [unitAmplitudePath, ParameterPath.exponentsAt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

lemma unitAmplitudePath_tauAt (v t : Fin 4 → ℝ) (s : ℝ) : (unitAmplitudePath v t).tauAt s = Real.smoothTransition s := by
  simp [unitAmplitudePath, ParameterPath.tauAt]

lemma unitAmplitudePath_endpoints (v t : Fin 4 → ℝ) : (unitAmplitudePath v t).tauAt 0 = 0 ∧ (unitAmplitudePath v t).exponentsAt 0 = v ∧ (unitAmplitudePath v t).tauAt 1 = 1 ∧
    (unitAmplitudePath v t).exponentsAt 1 = t := by
  refine ⟨by rw [unitAmplitudePath_tauAt, Real.smoothTransition.zero], ?_, by rw [unitAmplitudePath_tauAt, Real.smoothTransition.one], ?_⟩ <;>
    funext i <;> rw [unitAmplitudePath_exponentsAt]
  · rw [Real.smoothTransition.zero]; ring
  · rw [Real.smoothTransition.one]; ring

lemma admissibleExponentsAt_of_lastTwo_eq_zero (b : ℝ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (y : Fin 4 → ℝ) (h2 : y 2 = 0) (h3 : y 3 = 0)
    (hs1 : ∀ n : ℤ, (2 + b) / 6 ≤ |1 / 2 - y 0 + 2 * n|)
    (hs3 : ∀ n : ℤ, (2 + b) / 6 ≤ |1 / 2 - (-y 0 + 2 * y 1) + 2 * n|)
    (hs4 : ∀ n : ℤ, (2 + b) / 6 ≤ |1 / 2 - (-y 0 - 2 * y 1) + 2 * n|)
    (hr0 : ∀ n : ℤ, 2 * y 0 = 2 * n + 1 ∨ 1 / 2 ≤ |2 * y 0 - (2 * n + 1)|)
    (hr1 : ∀ n : ℤ, 2 * y 1 = 2 * n + 1 ∨ 1 / 2 ≤ |2 * y 1 - (2 * n + 1)|) : AdmissibleExponentsAt b y := by
  have hk : coneExponent b / 2 = (2 + b) / 6 := by unfold coneExponent; ring
  refine ⟨⟨hb0, hb1⟩, fun n s _ => ?_, fun i hi n => ?_⟩
  · simp only [hk, h2, h3, mul_zero, add_zero]
    exact ⟨hs1 n, hs1 n, hs3 n, hs4 n⟩
  · rcases hi with rfl | rfl
    · exact hr0 n
    · exact hr1 n

lemma isAdmissible_unitAmplitudePath_of_bounds (v t : Fin 4 → ℝ) (f0 f1 : ℝ → ℝ) (e0 : ∀ b, v 0 + b * (t 0 - v 0) = f0 b)
    (e1 : ∀ b, v 1 + b * (t 1 - v 1) = f1 b) (hv₂ : v 2 = 0) (hv₃ : v 3 = 0) (t2 : t 2 = 0) (t3 : t 3 = 0)
    (hs1 : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ n : ℤ, (2 + b) / 6 ≤ |1 / 2 - f0 b + 2 * n|)
    (hs3 : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ n : ℤ, (2 + b) / 6 ≤ |1 / 2 - (-f0 b + 2 * f1 b) + 2 * n|)
    (hs4 : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ n : ℤ, (2 + b) / 6 ≤ |1 / 2 - (-f0 b - 2 * f1 b) + 2 * n|)
    (hr0 : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ n : ℤ, 2 * f0 b = 2 * n + 1 ∨ 1 / 2 ≤ |2 * f0 b - (2 * n + 1)|)
    (hr1 : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ n : ℤ, 2 * f1 b = 2 * n + 1 ∨ 1 / 2 ≤ |2 * f1 b - (2 * n + 1)|)
    (hc0 : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ n : ℤ, 2 * f0 b = 2 * n + 1 → t 0 = v 0)
    (hc1 : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ n : ℤ, 2 * f1 b = 2 * n + 1 → t 1 = v 1) :
    (unitAmplitudePath v t).IsAdmissible := by
  have hb0 := Real.smoothTransition.nonneg
  have hb1 := Real.smoothTransition.le_one
  refine ⟨fun s => ?_, fun i hi s n h => ?_⟩
  · rw [unitAmplitudePath_tauAt]
    refine admissibleExponentsAt_of_lastTwo_eq_zero _ (hb0 s) (hb1 s) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [unitAmplitudePath_exponentsAt, e0, e1, hv₂, hv₃, t2, t3]
    · ring
    · ring
    · exact hs1 _ (hb0 s) (hb1 s)
    · exact hs3 _ (hb0 s) (hb1 s)
    · exact hs4 _ (hb0 s) (hb1 s)
    · exact hr0 _ (hb0 s) (hb1 s)
    · exact hr1 _ (hb0 s) (hb1 s)
  · show t i = v i
    rcases hi with rfl | rfl
    · rw [unitAmplitudePath_exponentsAt, e0] at h; exact hc0 _ (hb0 s) (hb1 s) n h
    · rw [unitAmplitudePath_exponentsAt, e1] at h; exact hc1 _ (hb0 s) (hb1 s) n h

lemma isAdmissible_unitAmplitudePath_baseType_zero : (unitAmplitudePath baseType 0).IsAdmissible :=
  isAdmissible_unitAmplitudePath_of_bounds _ _ (fun b => (1 - b) / 6) (fun b => (1 - b) / 6) (by intro b; norm_num [baseType]; try ring) (by intro b; norm_num [baseType]; try ring)
    (by simp [baseType]) (by simp [baseType]) rfl rfl
    (by intro b hb0 hb1 n; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> rw [le_abs] <;> first | (left; linarith) | (right; linarith)) (by intro b hb0 hb1 n; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> rw [le_abs] <;> first | (left; linarith) | (right; linarith)) (by intro b hb0 hb1 n; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> rw [le_abs] <;> first | (left; linarith) | (right; linarith)) (by intro b hb0 hb1 n; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> first | (left; linarith) | (right; rw [le_abs]; first | (left; linarith) | (right; linarith))) (by intro b hb0 hb1 n; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> first | (left; linarith) | (right; rw [le_abs]; first | (left; linarith) | (right; linarith))) (by intro b hb0 hb1 n hn; exfalso; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> linarith) (by intro b hb0 hb1 n hn; exfalso; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> linarith)

lemma isAdmissible_unitAmplitudePath_first_coord_to_zero : (unitAmplitudePath ![1 / 6, -1 / 2, 0, 0] ![0, -1 / 2, 0, 0]).IsAdmissible :=
  isAdmissible_unitAmplitudePath_of_bounds _ _ (fun b => (1 - b) / 6) (fun b => -1 / 2) (by intro b; norm_num; try ring) (by intro b; norm_num; try ring)
    rfl rfl rfl rfl
    (by intro b hb0 hb1 n; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> rw [le_abs] <;> first | (left; linarith) | (right; linarith)) (by intro b hb0 hb1 n; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> rw [le_abs] <;> first | (left; linarith) | (right; linarith)) (by intro b hb0 hb1 n; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> rw [le_abs] <;> first | (left; linarith) | (right; linarith)) (by intro b hb0 hb1 n; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> first | (left; linarith) | (right; rw [le_abs]; first | (left; linarith) | (right; linarith))) (by intro b hb0 hb1 n; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> first | (left; linarith) | (right; rw [le_abs]; first | (left; linarith) | (right; linarith))) (by intro b hb0 hb1 n hn; exfalso; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> linarith) (by intro _ _ _ _ _; norm_num)

lemma isAdmissible_unitAmplitudePath_second_coord_to_quarter : (unitAmplitudePath ![-1 / 2, 1 / 6, 0, 0] ![-1 / 2, 1 / 4, 0, 0]).IsAdmissible :=
  isAdmissible_unitAmplitudePath_of_bounds _ _ (fun b => -1 / 2) (fun b => 1 / 6 + b / 12) (by intro b; norm_num; try ring) (by intro b; norm_num; try ring)
    rfl rfl rfl rfl
    (by intro b hb0 hb1 n; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> rw [le_abs] <;> first | (left; linarith) | (right; linarith)) (by intro b hb0 hb1 n; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> rw [le_abs] <;> first | (left; linarith) | (right; linarith)) (by intro b hb0 hb1 n; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> rw [le_abs] <;> first | (left; linarith) | (right; linarith)) (by intro b hb0 hb1 n; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> first | (left; linarith) | (right; rw [le_abs]; first | (left; linarith) | (right; linarith))) (by intro b hb0 hb1 n; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> first | (left; linarith) | (right; rw [le_abs]; first | (left; linarith) | (right; linarith))) (by intro _ _ _ _ _; norm_num) (by intro b hb0 hb1 n hn; exfalso; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> linarith)

lemma isAdmissible_unitAmplitudePath_const_neg_half : (unitAmplitudePath ![-1 / 2, -1 / 2, 0, 0] ![-1 / 2, -1 / 2, 0, 0]).IsAdmissible :=
  isAdmissible_unitAmplitudePath_of_bounds _ _ (fun b => -1 / 2) (fun b => -1 / 2) (by intro b; norm_num; try ring) (by intro b; norm_num; try ring)
    rfl rfl rfl rfl
    (by intro b hb0 hb1 n; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> rw [le_abs] <;> first | (left; linarith) | (right; linarith)) (by intro b hb0 hb1 n; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> rw [le_abs] <;> first | (left; linarith) | (right; linarith)) (by intro b hb0 hb1 n; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> rw [le_abs] <;> first | (left; linarith) | (right; linarith)) (by intro b hb0 hb1 n; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> first | (left; linarith) | (right; rw [le_abs]; first | (left; linarith) | (right; linarith))) (by intro b hb0 hb1 n; refine int_cases_le_neg_two_or_neg_one_or_zero_or_one_le n (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) <;> first | (left; linarith) | (right; rw [le_abs]; first | (left; linarith) | (right; linarith))) (by intro _ _ _ _ _; norm_num) (by intro _ _ _ _ _; norm_num)

end AdmissiblePathConstruction
end MonopoleEquations
