import MonopoleEquations.CuspNeckDensities.ParametrizedBaseCharts
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex
noncomputable section
namespace MonopoleEquations.ThickPuncturedDiscCharts

theorem analyticAt_invFunOn_and_deriv_of_injOn {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D) (hinj : InjOn f D)
    (hf : ∀ b ∈ D, AnalyticAt ℂ f b ∧ deriv f b ≠ 0) : ∀ b ∈ D,
    AnalyticAt ℂ (Function.invFunOn f D) (f b) ∧ deriv (Function.invFunOn f D) (f b) = (deriv f b)⁻¹ ∧
    ∀ᶠ w in 𝓝 (f b), Function.invFunOn f D w ∈ D ∧ f (Function.invFunOn f D w) = w := by
  have key : ∀ b ∈ D, HasStrictDerivAt (Function.invFunOn f D) (deriv f b)⁻¹ (f b) := by
    intro b hb
    have hs := (hf b hb).1.hasStrictDerivAt
    refine hs.to_local_left_inverse (hf b hb).2 ?_
    filter_upwards [hD.mem_nhds hb] with x hx
    exact hinj.leftInvOn_invFunOn hx
  have ev : ∀ b ∈ D, ∀ᶠ w in 𝓝 (f b), ∃ x ∈ D, f x = w := by
    intro b hb
    have hs := (hf b hb).1.hasStrictDerivAt
    have hm := hs.map_nhds_eq (hf b hb).2
    rw [← hm, Filter.eventually_map]
    filter_upwards [hD.mem_nhds hb] with x hx using ⟨x, hx, rfl⟩
  intro b hb
  refine ⟨?_, (key b hb).hasDerivAt.deriv, ?_⟩
  · rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [ev b hb] with w ⟨x, hx, hxw⟩
    subst hxw
    exact (key x hx).hasDerivAt.differentiableAt
  · filter_upwards [ev b hb] with w ⟨x, hx, hxw⟩
    subst hxw
    rw [hinj.leftInvOn_invFunOn hx]
    exact ⟨hx, rfl⟩

end MonopoleEquations.ThickPuncturedDiscCharts
