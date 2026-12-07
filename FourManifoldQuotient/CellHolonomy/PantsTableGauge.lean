import FourManifoldQuotient.CellHolonomy.PantsTableSubgroup

open Set unitInterval Classical Real

namespace FourManifoldQuotient

namespace PantsHolonomy

theorem liftPotential_mem_subgroup {X G E : Type} [TopologicalSpace X] [Group G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (H : Holonomy X G) (S : Subgroup G) (hS : ∀ ⦃p q : X⦄ (γ : Path p q), H.toFun γ ∈ S)
    {A : Set E} (f : C(A, X)) (c z : E) : liftPotential H f c z ∈ S := by
  unfold liftPotential potential
  split_ifs
  · exact hS _
  · exact one_mem _
  · exact one_mem _

theorem pantsGauge_mem_subgroup {G : Type} [Group G] {ρ : ℂ → ℝ} (hρc : ContinuousOn ρ {w | w ≠ 1 ∧ w ≠ -1})
    (hρp : ∀ w, w ≠ 1 → w ≠ -1 → 0 < ρ w) (K : Holonomy ↥(pantsTube ρ) G) (S : Subgroup G)
    (hS : ∀ ⦃p q : ↥(pantsTube ρ)⦄ (γ : Path p q), K.toFun γ ∈ S) (p : ↥(pantsTube ρ)) :
    pantsGauge hρc hρp K p ∈ S := by
  have hF : ∀ sg z, halfPlanePotential hρc hρp K sg z ∈ S := fun sg z => liftPotential_mem_subgroup K S hS _ _ _
  unfold pantsGauge
  split_ifs
  · exact hF _ _
  · exact mul_mem (mul_mem (hF _ _) (inv_mem (hF _ _))) (hF _ _)

end PantsHolonomy

open PantsHolonomy in
theorem hasPantsTableGauge : HasPantsTableGauge := by
  intro ρ hρc hρp G _ K p₀
  let c := pantsGauge hρc hρp K p₀
  let φ : G →* G := (MulAut.conj c⁻¹).toMonoidHom
  have hpants : IsPantsTable (K.gaugeTransform (pantsGauge hρc hρp K)) (loopAroundNegOne hρc hρp K) (loopAroundOne hρc hρp K) (meridianHolonomy hρc hρp K) :=
    ⟨commute_meridianHolonomy_loopAroundNegOne hρc hρp K, commute_meridianHolonomy_loopAroundOne hρc hρp K,
      fun _ _ γ θ h1 h2 => toFun_gaugeTransform_pantsGauge_of_im_nonneg hρc hρp K γ θ h1 h2,
      fun _ _ γ θ h1 h2 => toFun_gaugeTransform_pantsGauge_of_im_nonpos hρc hρp K γ θ h1 h2,
      fun _ _ γ => gaugedHolonomy_mem_tableSubgroup hρc hρp K γ⟩
  refine ⟨fun p => c⁻¹ * pantsGauge hρc hρp K p, φ (loopAroundNegOne hρc hρp K), φ (loopAroundOne hρc hρp K), φ (meridianHolonomy hρc hρp K),
    by simp [c], isPantsTable_map hpants φ ?_, ?_⟩
  · intro p q γ
    show c⁻¹ * pantsGauge hρc hρp K p * K.toFun γ * (c⁻¹ * pantsGauge hρc hρp K q)⁻¹ =
      MulAut.conj c⁻¹ (pantsGauge hρc hρp K p * K.toFun γ * (pantsGauge hρc hρp K q)⁻¹)
    rw [MulAut.conj_apply]; group
  · intro S hS p
    exact mul_mem (inv_mem (pantsGauge_mem_subgroup hρc hρp K S hS p₀)) (pantsGauge_mem_subgroup hρc hρp K S hS p)

instance instFactHasPantsTableGauge : Fact HasPantsTableGauge := ⟨hasPantsTableGauge⟩

end FourManifoldQuotient
