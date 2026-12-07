import MonopoleEquations.RadialAndCylinderGauges.DbarPolarDerivatives
open scoped Real Topology
open MeasureTheory Filter Metric Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DbarSupEstimate

theorem dbarSupBound : DbarSupBound := by
  intro ρ hρ
  refine ⟨128 * (2 * π) ^ 3 * (ρ + 1) ^ 4, ?_⟩
  intro E _ _ _ J hJ f hf hsupp z
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hout : ∀ x : ℂ, ρ ≤ ‖x‖ → f x = 0 ∧ PlanarFieldEquations.dbar J f x = 0 := by
    intro x hx
    have hx' : x ∉ tsupport f := fun h => by
      have := hsupp h; rw [mem_ball_zero_iff] at this; linarith
    refine ⟨image_eq_zero_of_notMem_tsupport hx', ?_⟩
    have hd : fderiv ℝ f x = 0 := by
      by_contra hne
      exact hx' (support_fderiv_subset ℝ hne)
    simp [PlanarFieldEquations.dbar, derivAlongReal, derivAlongImag, hd]
  have hdb : Continuous (PlanarFieldEquations.dbar J f) := by
    unfold PlanarFieldEquations.dbar; have := continuous_derivAlongReal hf; have := continuous_derivAlongImag hf; fun_prop
  have hC : 0 ≤ 128 * (2 * π) ^ 3 * (ρ + 1) ^ 4 := by positivity
  have hI : 0 ≤ ∫ x, ‖PlanarFieldEquations.dbar J f x‖ ^ 4 := integral_nonneg fun _ => by positivity
  by_cases hz : ‖z‖ < ρ
  · have hU : ∀ θ, f (polarPoint z ((ρ + 1) ^ 2) θ) = 0 := fun θ =>
      (hout _ (by have := sub_norm_le_norm_polarPoint z (sq_nonneg (ρ + 1)) θ; nlinarith)).1
    have h1 := norm_le_integral_norm_dbar_polar hJ hf z (by linarith : (0:ℝ) ≤ ρ + 1) hU
    have h2 := pow_four_integral_polar_sq_le_integral_pow_four (ρ := ρ) (fun x => ‖PlanarFieldEquations.dbar J f x‖) (by fun_prop) (fun _ => norm_nonneg _)
      (fun x hx => by simp [(hout x hx).2]) z (by linarith : (0:ℝ) ≤ ρ + 1)
    calc ‖f z‖ ^ 4 ≤ (∫ θ in (-π)..π, ∫ u in (0:ℝ)..ρ + 1, 4 * u * ‖PlanarFieldEquations.dbar J f (polarPoint z (u ^ 2) θ)‖) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 4
      _ ≤ _ := h2
  · rw [(hout z (not_lt.1 hz)).1, norm_zero, zero_pow (by norm_num)]
    exact mul_nonneg hC hI

instance instFactDbarSupBound : Fact DbarSupBound := ⟨dbarSupBound⟩

end MonopoleEquations
