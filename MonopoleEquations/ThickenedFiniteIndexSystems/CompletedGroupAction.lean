import MonopoleEquations.ThickenedFiniteIndexSystems.ThickeningAugmentation
import MonopoleEquations.ThickenedFiniteIndexSystems.PerturbedSliceRegularity
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace CompletedScaleRegularity

section
variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  (𝒮 : ScaledGaugeSystem SX SY SL SA ST) {k : ℕ} {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G} {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}

def completedAction (k : ℕ) (t : ℝ) (h : 𝒮.algebraScale.CompletedLevel (k + 2)) (x : 𝒮.configScale.CompletedLevel (k + 1)) : 𝒮.configScale.CompletedLevel (k + 1) :=
  𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configRep h x +
    𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (k + 1) (k + 2) (k + 1) 𝒮.derivCoupling (𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covDeriv t) h) h

theorem action_eq_completedAction (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (g : G) (x : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒢.action t g x = completedAction 𝒮 k t (val g) x := by
  rw [hR.action_eq, hR.configurationAction_eq]; rfl

theorem continuous_completedAction (hV : 𝒮.IsAdmissible) :
    Continuous (fun p : ℝ × 𝒮.algebraScale.CompletedLevel (k + 2) × 𝒮.configScale.CompletedLevel (k + 1) => completedAction 𝒮 k p.1 p.2.1 p.2.2) := by
  have hn : Continuous fun t => 𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covDeriv t) :=
    ((hV.smoothFirstOrder_covariantDeriv (k + 1)).2).continuous
  unfold completedAction
  refine Continuous.add ?_ ?_
  · exact (continuous_const.clm_apply continuous_snd.fst).clm_apply continuous_snd.snd
  · exact (continuous_const.clm_apply ((hn.comp continuous_fst).clm_apply continuous_snd.fst)).clm_apply
      continuous_snd.fst

variable [Fact ContinuousExtensionProperties]

theorem completedAction_toCompletedLevel (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (t : ℝ) (w : SA) (u : SX) :
    completedAction 𝒮 k t (𝒮.algebraScale.toCompletedLevel (k + 2) w) (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.toCompletedLevel (k + 1) (𝒮.gaugeAction t w u) := by
  unfold completedAction ScaledGaugeSystem.gaugeAction
  rw [bilinearExtension_toCompletedLevel _ _ _ _ (hV.configRep_isTameBilinear (k + 2) (k + 1) (by omega) (by omega)).1,
    continuousExtension_toCompletedLevel _ _ _ ((hV.smoothFirstOrder_covariantDeriv (k + 1)).1 t),
    bilinearExtension_toCompletedLevel _ _ _ _ (hV.derivCoupling_isTameBilinear (k + 2) (k + 1) (by omega) (by omega)).2, map_add]

theorem apply_eq_of_continuous_of_eq_on_toCompletedLevel {Z : Type} [TopologicalSpace Z] [T2Space Z] (hR : 𝒮.IsLevelCompletion k J 𝒢 val)
    (F1 F2 : 𝒮.algebraScale.CompletedLevel (k + 2) × 𝒮.configScale.CompletedLevel (k + 1) → Z) (c1 : Continuous F1) (c2 : Continuous F2)
    (h : ∀ w ∈ 𝒮.gaugeGroup, ∀ u, F1 (𝒮.algebraScale.toCompletedLevel (k + 2) w, 𝒮.configScale.toCompletedLevel (k + 1) u) = F2 (𝒮.algebraScale.toCompletedLevel (k + 2) w, 𝒮.configScale.toCompletedLevel (k + 1) u))
    (g : G) (x : 𝒮.configScale.CompletedLevel (k + 1)) : F1 (val g, x) = F2 (val g, x) := by
  have hEq : EqOn F1 F2 ((𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup) ×ˢ range (𝒮.configScale.toCompletedLevel (k + 1))) := by
    rintro ⟨_, _⟩ ⟨⟨w, hw, rfl⟩, ⟨u, rfl⟩⟩
    exact h w hw u
  have hcl := hEq.closure c1 c2
  rw [closure_prod_eq, (denseRange_toCompletedLevel _ _).closure_range, ← hR.range_eq_closure] at hcl
  exact hcl (show (val g, x) ∈ range val ×ˢ univ from ⟨⟨g, rfl⟩, mem_univ x⟩)
end

end CompletedScaleRegularity
end MonopoleEquations
