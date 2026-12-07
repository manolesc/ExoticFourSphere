import Mathlib
open Real Filter
noncomputable section
namespace MonopoleEquations.StripHeightEstimates

def ParameterInequalities (A CB C R R₁ L : ℝ) : Prop := 1 ≤ A → 1 ≤ CB → 1 ≤ C → 0 ≤ R →
  1 ≤ L ∧ A ≤ L ∧ L ^ (1 / 4 : ℝ) * Real.exp (C * (R + 4) + 1) ≤ L / 10 ^ 7 ∧
  2 * π * CB * (1 + L ^ (1 / 4 : ℝ) * Real.exp (C * (R + 4) + 1)) * L ^ (-1 / 3 : ℝ) ≤ 1 ∧
  2 * Real.exp (R₁ / 2) / L ^ 4 *
    ((1 + (L ^ (1 / 4 : ℝ) * Real.exp (C * (R + 4) + 1) + 2 * L ^ (1 / 5 : ℝ))) * (CB * (π * L ^ 3))) ≤ 1 ∧
  2 * Real.exp (R₁ / 2) / L ^ 4 * ((1 + (L + A)) * (CB * L)) ≤ 1 ∧
  2 * Real.exp (R₁ / 2) / L ^ 4 * ((1 + (L + A)) * (CB * CB)) ≤ 1 ∧
  2 * Real.exp (R₁ / 2) / L ^ 4 * (CB * (2 * π * L ^ 3) +
    (2 * L + 2 * A) * (CB * (2 * π * L ^ 3)) * Real.exp (2 * C - R₁)) ≤ 1

set_option maxHeartbeats 1600000 in
theorem eventually_parameterInequalities (A CB C R : ℝ) : ∀ᶠ R₁ in atTop, ∀ᶠ L in atTop, ParameterInequalities A CB C R R₁ L := by
  by_cases h : 1 ≤ A ∧ 1 ≤ CB ∧ 1 ≤ C ∧ 0 ≤ R
  swap
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ hA hCB hC hR => absurd ⟨hA, hCB, hC, hR⟩ h
  obtain ⟨hA, hCB, hC, hR⟩ := h
  set E := Real.exp (C * (R + 4) + 1) with hEdef
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  filter_upwards [eventually_ge_atTop (2 * (2 * C - Real.log (1 / (128 * CB))))] with R₁ hR₁
  have hZ : Real.exp (2 * C - R₁ / 2) ≤ 1 / (128 * CB) := by
    rw [← Real.exp_log (by positivity : (0:ℝ) < 1 / (128 * CB))]
    exact Real.exp_le_exp.mpr (by linarith)
  set e := Real.exp (R₁ / 2) with he
  have he1 : 1 ≤ e ∨ e < 1 := le_or_gt 1 e
  have he0 : 0 < e := Real.exp_pos _
  set K := 10 ^ 7 * CB * CB * E * (e + 1) with hK
  have hK1 : 1 ≤ K := by
    have : 1 ≤ CB * CB := by nlinarith
    have : 1 ≤ CB * CB * E := by nlinarith
    have : 1 ≤ CB * CB * E * (e + 1) := by nlinarith
    nlinarith
  have hKe : 32 * CB * CB * E * e ≤ K := by
    have : 0 ≤ CB * CB * E := by positivity
    nlinarith
  have hKE : 10 ^ 7 * E ≤ K := by
    have h1 : 1 ≤ CB * CB * (e + 1) := by nlinarith
    calc 10 ^ 7 * E = 10 ^ 7 * E * 1 := by ring
      _ ≤ 10 ^ 7 * E * (CB * CB * (e + 1)) := by gcongr
      _ = K := by rw [hK]; ring
  filter_upwards [eventually_ge_atTop (max K A), (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3 / 4)).eventually_ge_atTop K,
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1 / 12)).eventually
      (ge_mem_nhds (by positivity : (0:ℝ) < 1 / (16 * CB * E)))] with L hL hL34 hL12
  intro _ _ _ _
  rw [← hEdef, ← he]
  have hCE : 1 ≤ CB * E := by nlinarith
  have hCe : 0 ≤ CB * e := by positivity
  have hbig : ∀ k : ℝ, k ≤ 32 → k * CB * e ≤ 32 * CB * CB * E * e := by
    intro k hk
    have := mul_le_mul_of_nonneg_left hCE hCe
    nlinarith
  have hbig2 : 6 * e * CB * CB ≤ 32 * CB * CB * E * e := by
    have := mul_le_mul_of_nonneg_left hE (by positivity : (0:ℝ) ≤ CB * CB * e)
    nlinarith
  clear_value e E K
  have hLK : K ≤ L := le_of_max_le_left hL
  have hLA : A ≤ L := le_of_max_le_right hL
  have hL1 : 1 ≤ L := hK1.trans hLK
  have hL0 : 0 < L := by linarith
  have hq : L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) = L := by
    rw [← Real.rpow_add hL0]; norm_num
  have hq1 : 1 ≤ L ^ (1 / 4 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hq5 : L ^ (1 / 5 : ℝ) ≤ L ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hq5' : 0 ≤ L ^ (1 / 5 : ℝ) := by positivity
  have h34 : 0 < L ^ (3 / 4 : ℝ) := by positivity
  have hL3 : 0 < L ^ 3 := by positivity
  have hL4 : L ^ 4 = L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) * L ^ 3 := by rw [hq]; ring
  refine ⟨hL1, hLA, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]
    calc L ^ (1 / 4 : ℝ) * E * 10 ^ 7 = L ^ (1 / 4 : ℝ) * (10 ^ 7 * E) := by ring
      _ ≤ L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left (hKE.trans hL34) (by positivity)
      _ = L := hq
  · have hm : L ^ (1 / 4 : ℝ) * L ^ (-1 / 3 : ℝ) = L ^ (-(1 / 12) : ℝ) := by
      rw [← Real.rpow_add hL0]; norm_num
    have hn : 0 ≤ L ^ (-1 / 3 : ℝ) := by positivity
    have h1 : 1 + L ^ (1 / 4 : ℝ) * E ≤ 2 * E * L ^ (1 / 4 : ℝ) := by nlinarith
    calc 2 * π * CB * (1 + L ^ (1 / 4 : ℝ) * E) * L ^ (-1 / 3 : ℝ)
        ≤ 2 * π * CB * (2 * E * L ^ (1 / 4 : ℝ)) * L ^ (-1 / 3 : ℝ) := by gcongr
      _ = 4 * π * CB * E * (L ^ (1 / 4 : ℝ) * L ^ (-1 / 3 : ℝ)) := by ring
      _ ≤ 4 * π * CB * E * (1 / (16 * CB * E)) := by rw [hm]; gcongr
      _ = π / 4 := by field_simp; ring
      _ ≤ 1 := by linarith
  · rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    have h1 : 1 + (L ^ (1 / 4 : ℝ) * E + 2 * L ^ (1 / 5 : ℝ)) ≤ 4 * E * L ^ (1 / 4 : ℝ) := by nlinarith
    have h2 : 8 * π * CB * E * e ≤ L ^ (3 / 4 : ℝ) := by
      have : 8 * π * CB * E * e ≤ 32 * CB * CB * E * e := by
        have h0 : 0 ≤ CB * E * e := by positivity
        have := mul_le_mul_of_nonneg_left hCB h0
        nlinarith
      linarith
    calc 2 * e * ((1 + (L ^ (1 / 4 : ℝ) * E + 2 * L ^ (1 / 5 : ℝ))) * (CB * (π * L ^ 3)))
        ≤ 2 * e * ((4 * E * L ^ (1 / 4 : ℝ)) * (CB * (π * L ^ 3))) := by gcongr
      _ = (8 * π * CB * E * e) * (L ^ (1 / 4 : ℝ) * L ^ 3) := by ring
      _ ≤ L ^ (3 / 4 : ℝ) * (L ^ (1 / 4 : ℝ) * L ^ 3) := by gcongr
      _ = L ^ 4 := by rw [hL4]; ring
  · rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    have h6 : 6 * e * CB ≤ L := by
      have := hbig 6 (by norm_num)
      linarith
    calc 2 * e * ((1 + (L + A)) * (CB * L)) ≤ 2 * e * ((3 * L) * (CB * L)) := by gcongr; linarith
      _ = (6 * e * CB) * L ^ 2 := by ring
      _ ≤ L * L ^ 2 := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = L ^ 3 := by ring
      _ ≤ L ^ 4 := pow_le_pow_right₀ hL1 (show 3 ≤ 4 by norm_num)
  · rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    have h6 : 6 * e * CB * CB ≤ L := by linarith
    calc 2 * e * ((1 + (L + A)) * (CB * CB)) ≤ 2 * e * ((3 * L) * (CB * CB)) := by gcongr; linarith
      _ = (6 * e * CB * CB) * L := by ring
      _ ≤ L * L := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = L ^ 2 := by ring
      _ ≤ L ^ 4 := pow_le_pow_right₀ hL1 (show 2 ≤ 4 by norm_num)
  · rw [div_mul_eq_mul_div, div_le_one (by positivity)]
    have hZe : e * Real.exp (2 * C - R₁) = Real.exp (2 * C - R₁ / 2) := by
      rw [he, ← Real.exp_add]; ring_nf
    have h8 : 8 * π * CB * e ≤ L := by
      have h0 := hbig (8 * π) (by linarith)
      linarith
    have t1 : 2 * e * (CB * (2 * π * L ^ 3)) ≤ L ^ 4 / 2 := by
      calc 2 * e * (CB * (2 * π * L ^ 3)) = (8 * π * CB * e) * L ^ 3 / 2 := by ring
        _ ≤ L * L ^ 3 / 2 := by gcongr
        _ = L ^ 4 / 2 := by ring
    have hCZ : CB * Real.exp (2 * C - R₁ / 2) ≤ 1 / 128 := by
      calc CB * Real.exp (2 * C - R₁ / 2) ≤ CB * (1 / (128 * CB)) := by gcongr
        _ = 1 / 128 := by field_simp
    have t2 : 2 * e * ((2 * L + 2 * A) * (CB * (2 * π * L ^ 3)) * Real.exp (2 * C - R₁)) ≤ L ^ 4 / 2 := by
      calc 2 * e * ((2 * L + 2 * A) * (CB * (2 * π * L ^ 3)) * Real.exp (2 * C - R₁))
          = 4 * π * (2 * L + 2 * A) * L ^ 3 * (CB * (e * Real.exp (2 * C - R₁))) := by ring
        _ ≤ 4 * π * (4 * L) * L ^ 3 * (1 / 128) := by
            rw [hZe]; gcongr; linarith
        _ = π / 8 * L ^ 4 := by ring
        _ ≤ L ^ 4 / 2 := by have := pow_pos hL0 4; nlinarith
    rw [mul_add]; linarith

end MonopoleEquations.StripHeightEstimates
