import Mathlib

open scoped Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace SuperpositionOperatorContinuity

theorem exists_continuous_extension_of_denseRange {α Y Z : Type} [NormedAddCommGroup Y] [MetricSpace Z] [CompleteSpace Z]
    (e : α → Y) (he : DenseRange e) (g : α → Z)
    (h : ∀ R : ℝ, ∃ C : ℝ, ∀ s, 0 < s → s ≤ 1 → ∀ a b, ‖e a‖ ≤ R → dist (e b) (e a) ≤ s →
      dist (g b) (g a) ≤ C * s) :
    ∃ f : Y → Z, Continuous f ∧ ∀ a, f (e a) = g a := by
  letI : TopologicalSpace α := TopologicalSpace.induced e inferInstance
  have di : IsDenseInducing e := ⟨⟨rfl⟩, he⟩
  have key : ∀ y, ∃ c, Tendsto g (comap e (𝓝 y)) (𝓝 c) := by
    intro y
    have hne : (comap e (𝓝 y)).NeBot := di.comap_nhds_neBot y
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨hne.map g, fun ε hε => ?_⟩)
    obtain ⟨C, hC⟩ := h (‖y‖ + 1)
    set s := min 1 (ε / (|C| + 1)) with hs
    have hs0 : 0 < s := lt_min one_pos (by positivity)
    have hs1 : s ≤ 1 := min_le_left _ _
    have hs2 : s * (|C| + 1) ≤ ε := by
      rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    refine ⟨g '' (e ⁻¹' Metric.ball y (s / 2)), image_mem_map (preimage_mem_comap
      (Metric.ball_mem_nhds y (by positivity))), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have ha' : dist (e a) y < s / 2 := ha
    have hb' : dist (e b) y < s / 2 := hb
    have h1 : ‖e b‖ ≤ ‖y‖ + 1 := by
      have := norm_sub_norm_le (e b) y
      rw [← dist_eq_norm] at this
      linarith
    have h2 : dist (e a) (e b) ≤ s := by
      have := dist_triangle_right (e a) (e b) y
      linarith
    have h3 := hC s hs0 hs1 b a h1 h2
    have h4 : C * s ≤ |C| * s := mul_le_mul_of_nonneg_right (le_abs_self C) hs0.le
    nlinarith
  exact ⟨di.extend g, di.continuous_extend key, fun a => di.extend_eq' key a⟩

end SuperpositionOperatorContinuity
end MonopoleEquations
