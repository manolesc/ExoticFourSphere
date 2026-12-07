import Mathlib
open MeasureTheory Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace SpinConnectionCoefficientBounds

theorem exists_pos_le_of_integral_le_of_linear_lower_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {η K R : ℝ}
    (hη : 0 < η) (hK : 0 < K) (hR : 0 < R) :
    ∃ b > 0, ∀ (x : E) (f g : E → ℝ), IntegrableOn g (ball x R) μ →
      (∀ y ∈ ball x R, 0 ≤ g y) → (∀ y ∈ ball x R, f y ≤ g y) →
      (∀ y ∈ ball x R, f x - K * ‖y - x‖ ≤ f y) →
      ∫ y in ball x R, g y ∂μ ≤ b → f x ≤ η := by
  set ρ := min R (η / (2 * K)) with hρdef
  have hρ : 0 < ρ := lt_min hR (by positivity)
  have hv1 : 0 < μ.real (ball (0 : E) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  refine ⟨η / 4 * (μ.real (ball (0 : E) 1) * ρ ^ Module.finrank ℝ E), by positivity, ?_⟩
  intro x f g hg hg0 hfg hL hint
  by_contra hc
  push_neg at hc
  have hsub : ball x ρ ⊆ ball x R := ball_subset_ball (min_le_left _ _)
  have hlow : ∀ y ∈ ball x ρ, η / 2 ≤ g y := by
    intro y hy
    have h1 := hL y (hsub hy)
    have h2 := hfg y (hsub hy)
    have h3 : ‖y - x‖ < ρ := by rwa [mem_ball, dist_eq_norm] at hy
    have h4 : K * ‖y - x‖ ≤ η / 2 := by
      calc K * ‖y - x‖ ≤ K * (η / (2 * K)) :=
            mul_le_mul_of_nonneg_left (h3.le.trans (min_le_right _ _)) hK.le
        _ = η / 2 := by field_simp
    linarith
  have hvol : μ.real (ball x ρ) = μ.real (ball (0 : E) 1) * ρ ^ Module.finrank ℝ E := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos μ x hρ, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
    ring
  have hgρ : ∫ y in ball x ρ, g y ∂μ ≤ ∫ y in ball x R, g y ∂μ :=
    setIntegral_mono_set hg ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall hg0))
      (Eventually.of_forall hsub)
  have hfin : μ (ball x ρ) ≠ ⊤ := measure_ball_lt_top.ne
  have hcst : ∫ y in ball x ρ, (η / 2) ∂μ ≤ ∫ y in ball x ρ, g y ∂μ :=
    setIntegral_mono_on (integrableOn_const hfin) (hg.mono_set hsub) measurableSet_ball hlow
  rw [setIntegral_const, smul_eq_mul, hvol] at hcst
  have : 0 < μ.real (ball (0 : E) 1) * ρ ^ Module.finrank ℝ E := by positivity
  nlinarith

end SpinConnectionCoefficientBounds
end MonopoleEquations
