import Mathlib
open Filter Topology Set
noncomputable section
namespace MonopoleEquations
namespace AnnulusDecayBarrier

lemma le_apply_zero_of_forall_pos (X : ℝ) (g : ℝ → ℝ) (hg : Continuous g) (h : ∀ σ > 0, X ≤ g σ) :
    X ≤ g 0 :=
  ge_of_tendsto (x := 𝓝[>] (0 : ℝ)) ((hg.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Ioi (0 : ℝ)) fun σ hσ => h σ hσ)

lemma sq_div_sq_rpow_mul_div_rpow_eq_inner (m a r : ℝ) (hm : 0 ≤ m) (ha : 0 < a) (hr : 0 < r) :
    ((m / a ^ 2) ^ 2) ^ (2 / 5 : ℝ) * (a / r) ^ (2 - 1 / 5 : ℝ) =
      (m * (a / r) ^ (1 / 4 : ℝ) / r ^ 2) ^ (4 / 5 : ℝ) := by
  rcases hm.eq_or_lt with h0 | hm
  · subst h0; simp [Real.zero_rpow (by norm_num : (2 / 5 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (4 / 5 : ℝ) ≠ 0)]
  have hL : 0 < ((m / a ^ 2) ^ 2) ^ (2 / 5 : ℝ) * (a / r) ^ (2 - 1 / 5 : ℝ) := by positivity
  have hR : 0 < (m * (a / r) ^ (1 / 4 : ℝ) / r ^ 2) ^ (4 / 5 : ℝ) := by positivity
  rw [← Real.exp_log hL, ← Real.exp_log hR]
  congr 1
  simp (disch := positivity) [Real.log_rpow, Real.log_mul, Real.log_div, Real.log_pow]
  ring

lemma sq_div_sq_rpow_mul_div_rpow_eq_outer (m b r : ℝ) (hm : 0 ≤ m) (hb : 0 < b) (hr : 0 < r) :
    ((m / b ^ 2) ^ 2) ^ (2 / 5 : ℝ) * (b / r) ^ (1 / 5 : ℝ) =
      (m * (r / b) ^ (7 / 4 : ℝ) / r ^ 2) ^ (4 / 5 : ℝ) := by
  rcases hm.eq_or_lt with h0 | hm
  · subst h0; simp [Real.zero_rpow (by norm_num : (2 / 5 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (4 / 5 : ℝ) ≠ 0)]
  have hL : 0 < ((m / b ^ 2) ^ 2) ^ (2 / 5 : ℝ) * (b / r) ^ (1 / 5 : ℝ) := by positivity
  have hR : 0 < (m * (r / b) ^ (7 / 4 : ℝ) / r ^ 2) ^ (4 / 5 : ℝ) := by positivity
  rw [← Real.exp_log hL, ← Real.exp_log hR]
  congr 1
  simp (disch := positivity) [Real.log_rpow, Real.log_mul, Real.log_div, Real.log_pow]
  ring

lemma sq_mul_sq_rpow_mul_rpow_eq_tail (N B r δ : ℝ) (hN : 0 < N) (hB : 0 ≤ B) (hr : 0 < r) :
    (N ^ 2 * B ^ 2) ^ (2 / 5 : ℝ) * r ^ ((2 * δ - 4) * (2 / 5)) =
      (N * B * r ^ δ / r ^ 2) ^ (4 / 5 : ℝ) := by
  rcases hB.eq_or_lt with h0 | hB
  · subst h0; simp [Real.zero_rpow (by norm_num : (2 / 5 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (4 / 5 : ℝ) ≠ 0)]
  have hL : 0 < (N ^ 2 * B ^ 2) ^ (2 / 5 : ℝ) * r ^ ((2 * δ - 4) * (2 / 5)) := by positivity
  have hR : 0 < (N * B * r ^ δ / r ^ 2) ^ (4 / 5 : ℝ) := by positivity
  rw [← Real.exp_log hL, ← Real.exp_log hR]
  congr 1
  simp (disch := positivity) [Real.log_rpow, Real.log_mul, Real.log_div, Real.log_pow]
  ring

lemma le_div_sq_of_rpow_le_sum (q CA N m₁ m₂ a b r B δ : ℝ) (hq : 0 ≤ q) (hCA : 0 < CA) (hN : 1 ≤ N) (hm₁ : 0 ≤ m₁)
    (hm₂ : 0 ≤ m₂) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hB : 0 ≤ B)
    (hY : (q ^ 2) ^ (2 / 5 : ℝ) ≤ CA * (((m₁ / a ^ 2) ^ 2) ^ (2 / 5 : ℝ) * (a / r) ^ (2 - 1 / 5 : ℝ) +
      ((m₂ / b ^ 2) ^ 2) ^ (2 / 5 : ℝ) * (b / r) ^ (1 / 5 : ℝ) +
      (N ^ 2 * B ^ 2) ^ (2 / 5 : ℝ) * r ^ ((2 * δ - 4) * (2 / 5)))) :
    q ≤ (3 * CA) ^ (5 / 4 : ℝ) * N *
      (m₁ * (a / r) ^ (1 / 4 : ℝ) + m₂ * (r / b) ^ (7 / 4 : ℝ) + B * r ^ δ) / r ^ 2 := by
  rw [sq_div_sq_rpow_mul_div_rpow_eq_inner m₁ a r hm₁ ha hr, sq_div_sq_rpow_mul_div_rpow_eq_outer m₂ b r hm₂ hb hr, sq_mul_sq_rpow_mul_rpow_eq_tail N B r δ (by linarith) hB hr] at hY
  set T1 := m₁ * (a / r) ^ (1 / 4 : ℝ) / r ^ 2 with hT1
  set T2 := m₂ * (r / b) ^ (7 / 4 : ℝ) / r ^ 2 with hT2
  set T3 := N * B * r ^ δ / r ^ 2 with hT3
  have h1 : 0 ≤ T1 := by positivity
  have h2 : 0 ≤ T2 := by positivity
  have h3 : 0 ≤ T3 := by
    have : 0 ≤ N := by linarith
    positivity
  have hT : 0 ≤ T1 + T2 + T3 := by linarith
  have p1 : T1 ^ (4 / 5 : ℝ) ≤ (T1 + T2 + T3) ^ (4 / 5 : ℝ) :=
    Real.rpow_le_rpow h1 (by linarith) (by norm_num)
  have p2 : T2 ^ (4 / 5 : ℝ) ≤ (T1 + T2 + T3) ^ (4 / 5 : ℝ) :=
    Real.rpow_le_rpow h2 (by linarith) (by norm_num)
  have p3 : T3 ^ (4 / 5 : ℝ) ≤ (T1 + T2 + T3) ^ (4 / 5 : ℝ) :=
    Real.rpow_le_rpow h3 (by linarith) (by norm_num)
  have hq2 : (q ^ 2) ^ (2 / 5 : ℝ) = q ^ (4 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq]; norm_num
  have hY' : q ^ (4 / 5 : ℝ) ≤ (3 * CA) * (T1 + T2 + T3) ^ (4 / 5 : ℝ) := by
    rw [← hq2]
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add p1 p2) p3) hCA.le
    linarith
  have hq' : q = (q ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) := by
    rw [← Real.rpow_mul hq]; norm_num
  have hstep : q ≤ (3 * CA) ^ (5 / 4 : ℝ) * (T1 + T2 + T3) := by
    rw [hq']
    calc (q ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) ≤ ((3 * CA) * (T1 + T2 + T3) ^ (4 / 5 : ℝ)) ^ (5 / 4 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hq _) hY' (by norm_num)
      _ = (3 * CA) ^ (5 / 4 : ℝ) * (T1 + T2 + T3) := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hT _), ← Real.rpow_mul hT]
          norm_num
  have hsum : T1 + T2 + T3 ≤
      N * (m₁ * (a / r) ^ (1 / 4 : ℝ) + m₂ * (r / b) ^ (7 / 4 : ℝ) + B * r ^ δ) / r ^ 2 := by
    rw [hT1, hT2, hT3, ← add_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have a1 : 0 ≤ m₁ * (a / r) ^ (1 / 4 : ℝ) := by positivity
    have a2 : 0 ≤ m₂ * (r / b) ^ (7 / 4 : ℝ) := by positivity
    nlinarith
  have hK : 0 ≤ (3 * CA) ^ (5 / 4 : ℝ) := by positivity
  calc q ≤ (3 * CA) ^ (5 / 4 : ℝ) * (T1 + T2 + T3) := hstep
    _ ≤ (3 * CA) ^ (5 / 4 : ℝ) *
        (N * (m₁ * (a / r) ^ (1 / 4 : ℝ) + m₂ * (r / b) ^ (7 / 4 : ℝ) + B * r ^ δ) / r ^ 2) :=
        mul_le_mul_of_nonneg_left hsum hK
    _ = _ := by ring

end AnnulusDecayBarrier
end MonopoleEquations
