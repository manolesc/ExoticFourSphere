import MonopoleEquations.ThinTubeGluing.BalancedGaugeFixingSurjectivity
open scoped Quaternion RealInnerProductSpace ContDiff Manifold Topology
open Filter Set
noncomputable section
namespace MonopoleEquations
open PlanarFieldEquations DeckPeriodicTubeSolutions BalancedGaugeFixing

theorem existsBalancedSliceProjection : ExistsBalancedSliceProjection := by
  intro X _ _ _ _ _ _ _ 𝒜 B M z hz hirr v hv
  obtain ⟨d, g, hd, hg, hsurj⟩ := exists_gaugeAction_gaugeCondition_comp_surjective M hz hirr
  obtain ⟨-, h2, -⟩ := smoothSections_ext_exists_and_exists_linearMap X 𝒜 B.configCocycle (configCocycle_isOrthogonalCocycle B) B.configCocycle (configCocycle_isOrthogonalCocycle B)
  obtain ⟨vs, hvs⟩ := h2 v hv
  obtain ⟨ξ, hξ⟩ := hsurj (g vs)
  have hW : g (vs - d ξ) = 0 := by
    rw [map_sub]; rw [LinearMap.comp_apply] at hξ; rw [hξ, sub_self]
  have h0 : ∀ a, ∀ x ∈ 𝒜.chartTarget a, balancedGaugeCondition (M.frame a) (z.toFields a) (v a - infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ.1 a)) x = 0 := by
    intro a x hx
    have h1 := hg (vs - d ξ) a x hx
    rw [hW] at h1
    have hev : v a - infinitesimalGaugeAction (M.frame a) (z.toFields a) (ξ.1 a) =ᶠ[𝓝 x] (vs - d ξ).1 a :=
      Filter.eventuallyEq_of_mem (((finiteAtlas_isAdmissible 𝒜).isOpen_chartTarget a).mem_nhds hx) fun y hy => by
        rw [Submodule.coe_sub, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hvs a hy, hd ξ a y hy]
    rw [balancedGaugeCondition_apply_congr rfl hev, ← h1]
    rfl
  exact ⟨ξ.1, ξ.2.1, h0, fun ξ' hξ' => integral_sq_norm_le_six_mul_of_balancedGaugeCondition M hz hv ξ.2.1 h0 hξ'⟩

instance instFactExistsBalancedSliceProjection : Fact ExistsBalancedSliceProjection := ⟨existsBalancedSliceProjection⟩

end MonopoleEquations
