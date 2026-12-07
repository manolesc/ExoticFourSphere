import MonopoleEquations.WeightedAnalysis.CompletedGaugeActionCompatibility
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CompletedGaugeGroupAction

section
variable {SX SY SL SW SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  {𝒮 : ScaledGaugeSliceSystem SX SY SL SW SA ST} {k : ℕ}

section
variable (hE : ContinuousExtensionProperties) (hv : 𝒮.IsWellPosed) (hk : 7 ≤ k)
include hE hv hk

theorem completedInfinitesimalGaugeAction_completedMul (a a' : 𝒮.algebraScale.CompletedLevel (k + 2)) (ξ : 𝒮.infinitesimalScale.CompletedLevel (k + 2)) :
    completedInfinitesimalGaugeAction 𝒮 k (completedMul 𝒮 k a a') ξ = completedInfinitesimalGaugeAction 𝒮 k a (completedInfinitesimalGaugeAction 𝒮 k a' ξ) := by
  have key := eq_of_mem_closure_of_denseRange (fun p : 𝒮.algebraScale.CompletedLevel (k + 2) × 𝒮.algebraScale.CompletedLevel (k + 2) => fun ξ => completedInfinitesimalGaugeAction 𝒮 k (completedMul 𝒮 k p.1 p.2) ξ)
    (fun p ξ => completedInfinitesimalGaugeAction 𝒮 k p.1 (completedInfinitesimalGaugeAction 𝒮 k p.2 ξ))
    ((continuous_completedInfinitesimalGaugeAction.comp ((continuous_completedMul 𝒮 k).comp continuous_fst)).clm_apply continuous_snd)
    ((continuous_completedInfinitesimalGaugeAction.comp (continuous_fst.comp continuous_fst)).clm_apply
      ((continuous_completedInfinitesimalGaugeAction.comp (continuous_snd.comp continuous_fst)).clm_apply continuous_snd))
    (range (𝒮.algebraScale.toCompletedLevel (k + 2)) ×ˢ range (𝒮.algebraScale.toCompletedLevel (k + 2))) (𝒮.infinitesimalScale.toCompletedLevel (k + 2)) (denseRange_embedding hE _ _) (by
      rintro ⟨a1, a2⟩ ⟨⟨g, rfl⟩, ⟨h, rfl⟩⟩ u
      rw [completedMul_toCompletedLevel hE hv hk, completedInfinitesimalGaugeAction_toCompletedLevel hE hv hk, completedInfinitesimalGaugeAction_toCompletedLevel hE hv hk, completedInfinitesimalGaugeAction_toCompletedLevel hE hv hk, (hv.representation_mul g h).2.2 u])
  exact key (a, a') (by rw [closure_prod_eq, (denseRange_embedding hE _ _).closure_range]; exact ⟨mem_univ _, mem_univ _⟩) ξ

theorem completedInfinitesimalGaugeAction_one : completedInfinitesimalGaugeAction 𝒮 k (𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one) = 1 := by
  have h : ⇑(completedInfinitesimalGaugeAction 𝒮 k (𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one)) = ⇑(1 : 𝒮.infinitesimalScale.CompletedLevel (k + 2) →L[ℝ] 𝒮.infinitesimalScale.CompletedLevel (k + 2)) :=
    (denseRange_embedding hE 𝒮.infinitesimalScale (k + 2)).equalizer (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous _) (funext fun ξ => by
        simp only [Function.comp_apply, ContinuousLinearMap.one_apply]
        rw [completedInfinitesimalGaugeAction_toCompletedLevel hE hv hk, hv.representation_one.2.2 ξ])
  exact ContinuousLinearMap.ext fun ξ => congrFun h ξ

theorem bilinearExtension_equationQuadratic_eq_inclusion (t : ℝ) (x y : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.equationQuadratic t) x y =
      𝒮.equationScale.inclusion (k + 1) k (𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) (k + 1) (𝒮.equationQuadratic t) x y) := by
  have hb : 𝒮.configScale.IsBoundedBilinear 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) (k + 1) (𝒮.equationQuadratic t) :=
    (hv.isTameBilinear_quadraticTerm t (k + 1) (k + 1) (by omega) le_rfl).1
  have hb' : 𝒮.configScale.IsBoundedBilinear 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.equationQuadratic t) := by
    obtain ⟨C, hC⟩ := hb
    exact ⟨C, fun u v => ((hE SY 𝒮.equationScale SY 𝒮.equationScale (k + 1) k).2.2.2.2.1 _ (by omega)).trans (hC u v)⟩
  have key := eq_of_mem_closure_of_denseRange (fun x : 𝒮.configScale.CompletedLevel (k + 1) => fun y => 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.equationQuadratic t) x y)
    (fun x y => 𝒮.equationScale.inclusion (k + 1) k (𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) (k + 1) (𝒮.equationQuadratic t) x y))
    (((ContinuousLinearMap.continuous _).comp continuous_fst).clm_apply continuous_snd)
    ((ContinuousLinearMap.continuous _).comp
      (((ContinuousLinearMap.continuous _).comp continuous_fst).clm_apply continuous_snd))
    (range (𝒮.configScale.toCompletedLevel (k + 1))) (𝒮.configScale.toCompletedLevel (k + 1)) (denseRange_embedding hE _ _) (by
      rintro _ ⟨u, rfl⟩ v
      rw [bilinearExtension_apply_embedding hE _ _ _ hb', bilinearExtension_apply_embedding hE _ _ _ hb,
        ((hE SY 𝒮.equationScale SY 𝒮.equationScale (k + 1) k).2.2.2.2.2.1 (by omega)).1])
  exact key x (by rw [(denseRange_embedding hE _ _).closure_range]; exact mem_univ _) y

theorem bilinearExtension_gaugeFixingQuadratic_eq_inclusion (t : ℝ) (x y : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.sliceScale (k + 1) (k + 1) k (𝒮.gaugeFixingQuadratic t) x y =
      𝒮.sliceScale.inclusion (k + 1) k (𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.sliceScale (k + 1) (k + 1) (k + 1) (𝒮.gaugeFixingQuadratic t) x y) := by
  have hb : 𝒮.configScale.IsBoundedBilinear 𝒮.configScale 𝒮.sliceScale (k + 1) (k + 1) (k + 1) (𝒮.gaugeFixingQuadratic t) :=
    (hv.isTameBilinear_gaugeFixingQuadraticTerm t (k + 1) (k + 1) (by omega) le_rfl).1
  have hb' : 𝒮.configScale.IsBoundedBilinear 𝒮.configScale 𝒮.sliceScale (k + 1) (k + 1) k (𝒮.gaugeFixingQuadratic t) := by
    obtain ⟨C, hC⟩ := hb
    exact ⟨C, fun u v => ((hE SW 𝒮.sliceScale SW 𝒮.sliceScale (k + 1) k).2.2.2.2.1 _ (by omega)).trans (hC u v)⟩
  have key := eq_of_mem_closure_of_denseRange (fun x : 𝒮.configScale.CompletedLevel (k + 1) => fun y => 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.sliceScale (k + 1) (k + 1) k (𝒮.gaugeFixingQuadratic t) x y)
    (fun x y => 𝒮.sliceScale.inclusion (k + 1) k (𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.sliceScale (k + 1) (k + 1) (k + 1) (𝒮.gaugeFixingQuadratic t) x y))
    (((ContinuousLinearMap.continuous _).comp continuous_fst).clm_apply continuous_snd)
    ((ContinuousLinearMap.continuous _).comp
      (((ContinuousLinearMap.continuous _).comp continuous_fst).clm_apply continuous_snd))
    (range (𝒮.configScale.toCompletedLevel (k + 1))) (𝒮.configScale.toCompletedLevel (k + 1)) (denseRange_embedding hE _ _) (by
      rintro _ ⟨u, rfl⟩ v
      rw [bilinearExtension_apply_embedding hE _ _ _ hb', bilinearExtension_apply_embedding hE _ _ _ hb,
        ((hE SW 𝒮.sliceScale SW 𝒮.sliceScale (k + 1) k).2.2.2.2.2.1 (by omega)).1])
  exact key x (by rw [(denseRange_embedding hE _ _).closure_range]; exact mem_univ _) y
end

variable {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.sliceScale.CompletedLevel k) G} {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}
variable (hE : ContinuousExtensionProperties) (hV : SliceCompletionValues) (hv : 𝒮.IsWellPosed) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val)
include hE hV hv hk hR

theorem infinitesimalAction_completedAction_of_mem_closure (t : ℝ) : ∀ a ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup), ∀ p : 𝒮.configScale.CompletedLevel (k + 1) × 𝒮.infinitesimalScale.CompletedLevel (k + 2),
    𝒢.infinitesimalAction t (completedAction 𝒮 k t a p.1) (completedInfinitesimalGaugeAction 𝒮 k a p.2) = completedConfigAction 𝒮 k a (𝒢.infinitesimalAction t p.1 p.2) :=
  eq_of_mem_closure_of_denseRange (fun a p => 𝒢.infinitesimalAction t (completedAction 𝒮 k t a p.1) (completedInfinitesimalGaugeAction 𝒮 k a p.2)) (fun a p => completedConfigAction 𝒮 k a (𝒢.infinitesimalAction t p.1 p.2))
    ((continuous_infinitesimalAction hE hV hv hk hR t).comp (((continuous_completedAction 𝒮 k t).comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk
      ((continuous_completedInfinitesimalGaugeAction.comp continuous_fst).clm_apply (continuous_snd.comp continuous_snd))))
    ((continuous_completedConfigAction.comp continuous_fst).clm_apply ((continuous_infinitesimalAction hE hV hv hk hR t).comp continuous_snd))
    _ (Prod.map (𝒮.configScale.toCompletedLevel (k + 1)) (𝒮.infinitesimalScale.toCompletedLevel (k + 2))) ((denseRange_embedding hE _ _).prodMap (denseRange_embedding hE _ _)) (by
      rintro _ ⟨g, hg, rfl⟩ ⟨u, η⟩
      simp only [Prod.map]
      rw [completedAction_toCompletedLevel hE hV hv hk hR t hg, completedInfinitesimalGaugeAction_toCompletedLevel hE hv hk, infinitesimalAction_toCompletedLevel hE hV hv hk hR, infinitesimalAction_toCompletedLevel hE hV hv hk hR,
        hv.infinitesimalAction_act t g hg u η, completedConfigAction_toCompletedLevel hE hv hk])

theorem completedInfinitesimalGaugeAction_inv (g : G) (ξ : 𝒮.infinitesimalScale.CompletedLevel (k + 2)) :
    completedInfinitesimalGaugeAction 𝒮 k (val g⁻¹) (completedInfinitesimalGaugeAction 𝒮 k (val g) ξ) = ξ ∧ completedInfinitesimalGaugeAction 𝒮 k (val g) (completedInfinitesimalGaugeAction 𝒮 k (val g⁻¹) ξ) = ξ := by
  have h1 : completedMul 𝒮 k (val g⁻¹) (val g) = 𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one := by
    rw [← hR.map_one, ← inv_mul_cancel g, hR.map_mul]; rfl
  have h2 : completedMul 𝒮 k (val g) (val g⁻¹) = 𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one := by
    rw [← hR.map_one, ← mul_inv_cancel g, hR.map_mul]; rfl
  refine ⟨?_, ?_⟩
  · rw [← completedInfinitesimalGaugeAction_completedMul hE hv hk, h1, completedInfinitesimalGaugeAction_one hE hv hk]; rfl
  · rw [← completedInfinitesimalGaugeAction_completedMul hE hv hk, h2, completedInfinitesimalGaugeAction_one hE hv hk]; rfl
end
end CompletedGaugeGroupAction
end MonopoleEquations
