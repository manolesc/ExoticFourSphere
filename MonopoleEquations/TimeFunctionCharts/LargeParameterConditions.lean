import MonopoleEquations.TimeFunctionCharts.BubbleGluingConditions
open Filter
noncomputable section
namespace MonopoleEquations.LargeParameterConditions
open MonopoleEquations.BubbleGluing

theorem eventually_le_mul_rpow_and_one_le_mul_sqrt (κ K : ℝ) (hκ : 0 < κ) :
    ∀ᶠ L : ℝ in atTop, K ≤ κ * L ^ (1 / 100 : ℝ) ∧ 1 ≤ κ * √L := by
  have h1 : Tendsto (fun L : ℝ => κ * L ^ (1 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).const_mul_atTop hκ
  have h2 : Tendsto (fun L : ℝ => κ * √L) atTop atTop :=
    Real.tendsto_sqrt_atTop.const_mul_atTop hκ
  exact (h1.eventually_ge_atTop K).and (h2.eventually_ge_atTop 1)

theorem largeParameters_of_isAdmissible (a : DeformationData) (C₁ : ℝ) (ok : a.IsAdmissible C₁) (h1 : 5 * a.constant + 20 ≤ a.radiusOffset) (hL : 1 ≤ a.depth)
    (hA : 1000 * a.lengthOffset ≤ a.depth) (hs : 1 ≤ a.constantData.kappa * √a.depth)
    (hK : a.dominatingConstant C₁ ≤ a.constantData.kappa * a.depth ^ (1 / 100 : ℝ)) : LargeParameters a C₁ := by
  obtain ⟨_, _, hC, _, hR, _, _, _, hκ, _⟩ := ok.constant_bounds
  have hL0 : 0 < a.depth := by linarith
  have hN : 12 ≤ a.defaultRadius := by
    have : 0 ≤ a.constant * (a.capRadius + 3) := by positivity
    simp only [DeformationData.defaultRadius]
    linarith
  refine ⟨ok, h1, hN, hL, hA, hs, fun p q hpq => ?_⟩
  calc a.dominatingConstant C₁ * a.depth ^ p ≤ (a.constantData.kappa * a.depth ^ (1 / 100 : ℝ)) * a.depth ^ p :=
        mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hL0.le _)
    _ = a.constantData.kappa * a.depth ^ (p + 1 / 100) := by rw [Real.rpow_add hL0]; ring
    _ ≤ a.constantData.kappa * a.depth ^ q :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL hpq) hκ.le

end MonopoleEquations.LargeParameterConditions

namespace MonopoleEquations.BubbleGluing

theorem largeParametersForAdmissible_holds : LargeParametersForAdmissible := by
  intro c κ CB Ks C C₁
  refine ⟨1, le_rfl, fun R C₀ η θ => ?_⟩
  filter_upwards [eventually_ge_atTop (5 * C + 20)] with R₁ h1
  have hev : ∀ᶠ L : ℝ in atTop, 0 < κ →
      ((c.lengthOffset + CB + C₁ + 1) * Real.exp (C * (R + 8) + (R₁ + C * (R + 3) + 10) + 30) ≤
        κ * L ^ (1 / 100 : ℝ) ∧ 1 ≤ κ * √L) := by
    by_cases hκ : 0 < κ
    · filter_upwards [MonopoleEquations.LargeParameterConditions.eventually_le_mul_rpow_and_one_le_mul_sqrt κ
        ((c.lengthOffset + CB + C₁ + 1) * Real.exp (C * (R + 8) + (R₁ + C * (R + 3) + 10) + 30)) hκ] with L h _
      exact h
    · exact Eventually.of_forall fun _ h => absurd h hκ
  filter_upwards [hev, eventually_ge_atTop 1, eventually_ge_atTop (1000 * c.lengthOffset)] with L k1 k2 k3
  intro a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 ok
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  obtain ⟨hK, hs⟩ := k1 ok.constant_bounds.2.2.2.2.2.2.2.2.1
  exact ⟨C₁, MonopoleEquations.LargeParameterConditions.largeParameters_of_isAdmissible a C₁ ok h1 k2 k3 hs hK⟩

instance instFactLargeParametersForAdmissible : Fact LargeParametersForAdmissible := ⟨largeParametersForAdmissible_holds⟩

end MonopoleEquations.BubbleGluing
