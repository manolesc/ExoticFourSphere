import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedActionCompatibility
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CompletedRepresentations

section
variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {k : ℕ}

section
variable (hE : ContinuousExtensionProperties) (hv : 𝒮.IsAdmissible) (hk : 7 ≤ k)
include hE hv hk

theorem completedInfinitesimalRep_completedMul (a a' : 𝒮.algebraScale.CompletedLevel (k + 2)) (ξ : 𝒮.infinitesimalScale.CompletedLevel (k + 2)) :
    completedInfinitesimalRep 𝒮 k (completedMul 𝒮 k a a') ξ = completedInfinitesimalRep 𝒮 k a (completedInfinitesimalRep 𝒮 k a' ξ) := by
  have key := eq_of_mem_closure_of_denseRange (fun p : 𝒮.algebraScale.CompletedLevel (k + 2) × 𝒮.algebraScale.CompletedLevel (k + 2) => fun ξ => completedInfinitesimalRep 𝒮 k (completedMul 𝒮 k p.1 p.2) ξ)
    (fun p ξ => completedInfinitesimalRep 𝒮 k p.1 (completedInfinitesimalRep 𝒮 k p.2 ξ))
    ((continuous_completedInfinitesimalRep.comp ((continuous_completedMul 𝒮 k).comp continuous_fst)).clm_apply continuous_snd)
    ((continuous_completedInfinitesimalRep.comp (continuous_fst.comp continuous_fst)).clm_apply
      ((continuous_completedInfinitesimalRep.comp (continuous_snd.comp continuous_fst)).clm_apply continuous_snd))
    (range (𝒮.algebraScale.toCompletedLevel (k + 2)) ×ˢ range (𝒮.algebraScale.toCompletedLevel (k + 2))) (𝒮.infinitesimalScale.toCompletedLevel (k + 2)) (denseRange_toCompletedLevel hE _ _) (by
      rintro ⟨a1, a2⟩ ⟨⟨g, rfl⟩, ⟨h, rfl⟩⟩ u
      rw [completedMul_toCompletedLevel hE hv hk, completedInfinitesimalRep_toCompletedLevel hE hv hk, completedInfinitesimalRep_toCompletedLevel hE hv hk, completedInfinitesimalRep_toCompletedLevel hE hv hk, (hv.representation_mul g h).2.2 u])
  exact key (a, a') (by rw [closure_prod_eq, (denseRange_toCompletedLevel hE _ _).closure_range]; exact ⟨mem_univ _, mem_univ _⟩) ξ

theorem completedInfinitesimalRep_one : completedInfinitesimalRep 𝒮 k (𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one) = 1 := by
  have h : ⇑(completedInfinitesimalRep 𝒮 k (𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one)) = ⇑(1 : 𝒮.infinitesimalScale.CompletedLevel (k + 2) →L[ℝ] 𝒮.infinitesimalScale.CompletedLevel (k + 2)) :=
    (denseRange_toCompletedLevel hE 𝒮.infinitesimalScale (k + 2)).equalizer (ContinuousLinearMap.continuous _)
      (ContinuousLinearMap.continuous _) (funext fun ξ => by
        simp only [Function.comp_apply, ContinuousLinearMap.one_apply]
        rw [completedInfinitesimalRep_toCompletedLevel hE hv hk, hv.representation_one.2.2 ξ])
  exact ContinuousLinearMap.ext fun ξ => congrFun h ξ

theorem bilinearExtension_quadraticTerm_eq_inclusion (t : ℝ) (x y : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t) x y =
      𝒮.equationScale.inclusion (k + 1) k (𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) (k + 1) (𝒮.quadraticTerm t) x y) := by
  have hb : 𝒮.configScale.IsBoundedBilinear 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) (k + 1) (𝒮.quadraticTerm t) :=
    (hv.quadraticTerm_isTameBilinear t (k + 1) (k + 1) (by omega) le_rfl).1
  have hb' : 𝒮.configScale.IsBoundedBilinear 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t) := by
    obtain ⟨C, hC⟩ := hb
    exact ⟨C, fun u v => ((hE SY 𝒮.equationScale SY 𝒮.equationScale (k + 1) k).2.2.2.2.1 _ (by omega)).trans (hC u v)⟩
  have key := eq_of_mem_closure_of_denseRange (fun x : 𝒮.configScale.CompletedLevel (k + 1) => fun y => 𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t) x y)
    (fun x y => 𝒮.equationScale.inclusion (k + 1) k (𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) (k + 1) (𝒮.quadraticTerm t) x y))
    (((ContinuousLinearMap.continuous _).comp continuous_fst).clm_apply continuous_snd)
    ((ContinuousLinearMap.continuous _).comp
      (((ContinuousLinearMap.continuous _).comp continuous_fst).clm_apply continuous_snd))
    (range (𝒮.configScale.toCompletedLevel (k + 1))) (𝒮.configScale.toCompletedLevel (k + 1)) (denseRange_toCompletedLevel hE _ _) (by
      rintro _ ⟨u, rfl⟩ v
      rw [bilinearExtension_toCompletedLevel hE _ _ _ hb', bilinearExtension_toCompletedLevel hE _ _ _ hb,
        ((hE SY 𝒮.equationScale SY 𝒮.equationScale (k + 1) k).2.2.2.2.2.1 (by omega)).1])
  exact key x (by rw [(denseRange_toCompletedLevel hE _ _).closure_range]; exact mem_univ _) y
end

variable {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G} {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}
variable (hE : ContinuousExtensionProperties) (hV : LevelCompletionExtendsSmoothData) (hv : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val)
include hE hV hv hk hR

theorem infinitesimalAction_completedAction_of_mem_closure (t : ℝ) : ∀ a ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup), ∀ p : 𝒮.configScale.CompletedLevel (k + 1) × 𝒮.infinitesimalScale.CompletedLevel (k + 2),
    𝒢.infinitesimalAction t (completedAction 𝒮 k t a p.1) (completedInfinitesimalRep 𝒮 k a p.2) = completedConfigRep 𝒮 k a (𝒢.infinitesimalAction t p.1 p.2) :=
  eq_of_mem_closure_of_denseRange (fun a p => 𝒢.infinitesimalAction t (completedAction 𝒮 k t a p.1) (completedInfinitesimalRep 𝒮 k a p.2)) (fun a p => completedConfigRep 𝒮 k a (𝒢.infinitesimalAction t p.1 p.2))
    ((continuous_infinitesimalAction_uncurry hE hV hv hk hR t).comp (((continuous_completedAction 𝒮 k t).comp (continuous_fst.prodMk
      (continuous_fst.comp continuous_snd))).prodMk
      ((continuous_completedInfinitesimalRep.comp continuous_fst).clm_apply (continuous_snd.comp continuous_snd))))
    ((continuous_completedConfigRep.comp continuous_fst).clm_apply ((continuous_infinitesimalAction_uncurry hE hV hv hk hR t).comp continuous_snd))
    _ (Prod.map (𝒮.configScale.toCompletedLevel (k + 1)) (𝒮.infinitesimalScale.toCompletedLevel (k + 2))) ((denseRange_toCompletedLevel hE _ _).prodMap (denseRange_toCompletedLevel hE _ _)) (by
      rintro _ ⟨g, hg, rfl⟩ ⟨u, η⟩
      simp only [Prod.map]
      rw [completedAction_toCompletedLevel hE hV hv hk hR t hg, completedInfinitesimalRep_toCompletedLevel hE hv hk, infinitesimalAction_toCompletedLevel hE hV hv hk hR, infinitesimalAction_toCompletedLevel hE hV hv hk hR,
        hv.infinitesimalAction_equivariant t g hg u η, completedConfigRep_toCompletedLevel hE hv hk])

theorem completedInfinitesimalRep_inv_cancel (g : G) (ξ : 𝒮.infinitesimalScale.CompletedLevel (k + 2)) :
    completedInfinitesimalRep 𝒮 k (val g⁻¹) (completedInfinitesimalRep 𝒮 k (val g) ξ) = ξ ∧ completedInfinitesimalRep 𝒮 k (val g) (completedInfinitesimalRep 𝒮 k (val g⁻¹) ξ) = ξ := by
  have h1 : completedMul 𝒮 k (val g⁻¹) (val g) = 𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one := by
    rw [← hR.map_one, ← inv_mul_cancel g, hR.map_mul]; rfl
  have h2 : completedMul 𝒮 k (val g) (val g⁻¹) = 𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one := by
    rw [← hR.map_one, ← mul_inv_cancel g, hR.map_mul]; rfl
  refine ⟨?_, ?_⟩
  · rw [← completedInfinitesimalRep_completedMul hE hv hk, h1, completedInfinitesimalRep_one hE hv hk]; rfl
  · rw [← completedInfinitesimalRep_completedMul hE hv hk, h2, completedInfinitesimalRep_one hE hv hk]; rfl
end
end CompletedRepresentations
end MonopoleEquations
