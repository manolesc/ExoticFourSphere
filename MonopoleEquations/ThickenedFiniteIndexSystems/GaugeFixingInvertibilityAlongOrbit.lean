import MonopoleEquations.ThickenedFiniteIndexSystems.LevelCompletion
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalGaugeFixingGaugeAlgebraTarget
variable {X Y L L' G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup L'] [NormedSpace ℝ L'] [Group G] {𝒢 : ParametrizedGaugeSystem X Y L L' G}

theorem actsTrivially_of_conj_actsTrivially (h : 𝒢.SatisfiesGlobalAxioms) (g g' : G) (hT : 𝒢.ActsTrivially (g⁻¹ * g' * g)) : 𝒢.ActsTrivially g' := by
  have e : g' = g * (g⁻¹ * g' * g) * g⁻¹ := by group
  refine ⟨fun t y => ?_, ?_, ?_⟩
  · rw [e, h.action_mul, h.action_mul, hT.1, ← h.action_mul, mul_inv_cancel, h.action_one]
  · rw [e, map_mul, map_mul, hT.2.1, mul_one, ← map_mul, mul_inv_cancel, map_one]
  · rw [e, map_mul, map_mul, hT.2.2, mul_one, ← map_mul, mul_inv_cancel, map_one]

theorem isInvertible_gaugeFixing_comp_infinitesimalAction_action (h : 𝒢.SatisfiesGlobalAxioms) (t : ℝ) (x : X) (g : G)
    (hinv : (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x).IsInvertible) :
    (𝒢.gaugeFixing t (𝒢.action t g x) ∘L 𝒢.infinitesimalAction t (𝒢.action t g x)).IsInvertible := by
  obtain ⟨a, ha⟩ := h.infinitesimalAction_equivariant g
  have key : 𝒢.gaugeFixing t (𝒢.action t g x) ∘L 𝒢.infinitesimalAction t (𝒢.action t g x) =
      ((𝒢.gaugeFixingAction g : L' ≃L[ℝ] L') : L' →L[ℝ] L') ∘L (𝒢.gaugeFixing t x ∘L 𝒢.infinitesimalAction t x) ∘L (a.symm : L →L[ℝ] L) := by
    ext η
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    conv_lhs => rw [← a.apply_symm_apply η]
    rw [ha t x, h.gaugeFixing_equivariant]
  rw [key]
  exact ContinuousLinearMap.isInvertible_equiv.comp (hinv.comp ContinuousLinearMap.isInvertible_equiv)

theorem mem_domain_action_of_mem (h : 𝒢.SatisfiesGlobalAxioms) (J : Set ℝ)
    (hΩ : 𝒢.domain = {z | z.1 ∈ J ∧ (𝒢.gaugeFixing z.1 z.2 ∘L 𝒢.infinitesimalAction z.1 z.2).IsInvertible ∧
      ∀ g, 𝒢.action z.1 g z.2 = z.2 → 𝒢.ActsTrivially g})
    (t : ℝ) (x : X) (g : G) (hz : (t, x) ∈ 𝒢.domain) : (t, 𝒢.action t g x) ∈ 𝒢.domain := by
  rw [hΩ] at hz ⊢
  obtain ⟨hJ, hinv, hfree⟩ := hz
  refine ⟨hJ, isInvertible_gaugeFixing_comp_infinitesimalAction_action h t x g hinv, fun g' hg' => ?_⟩
  apply actsTrivially_of_conj_actsTrivially h g g'
  apply hfree
  show 𝒢.action t (g⁻¹ * g' * g) x = x
  rw [h.action_mul, h.action_mul, hg', ← h.action_mul, inv_mul_cancel, h.action_one]

end LocalGaugeFixingGaugeAlgebraTarget
end MonopoleEquations
