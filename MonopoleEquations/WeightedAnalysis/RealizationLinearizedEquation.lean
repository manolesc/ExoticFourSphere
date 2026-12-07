import MonopoleEquations.WeightedAnalysis.RealizationInfinitesimalAction
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealizationFormulas
open InnerProductScale

variable {SX SY SL SW SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  {𝒮 : ScaledGaugeSliceSystem SX SY SL SW SA ST} {k : ℕ} [Fact ContinuousExtensionProperties]

theorem isBoundedLinear_infinitesimalAction_and_extension_eq (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k) (t : ℝ) (u : SX) :
    𝒮.infinitesimalScale.IsBoundedLinear 𝒮.configScale (k + 2) (k + 1) (𝒮.infinitesimalAction t u) ∧
    𝒮.infinitesimalScale.continuousExtension 𝒮.configScale (k + 2) (k + 1) (𝒮.infinitesimalAction t u) =
      (𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configAction).flip (𝒮.configScale.toCompletedLevel (k + 1) u) ∘L
        𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.ofInfinitesimalGauge +
      (𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (k + 1) (k + 2) (k + 1) 𝒮.inhomogeneousTerm).flip (𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one) ∘L
        𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covariantDeriv t) ∘L 𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.ofInfinitesimalGauge :=
  isBoundedLinear_and_continuousExtension_eq _ _ _ fun ξ => by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, continuousExtension_toCompletedLevel _ _ (hV.isBoundedLinear_generatorEmbedding (k + 2)), continuousExtension_toCompletedLevel _ _ ((hV.isSmoothFirstOrderPath_covariantDeriv (k + 1)).1 t),
      bilinearExtension_toCompletedLevel _ _ _ (isBoundedBilinear_configAction hV hk), bilinearExtension_toCompletedLevel _ _ _ (isBoundedBilinear_inhomogeneousTerm hV hk), ScaledGaugeSliceSystem.infinitesimalAction, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.flip_apply, map_add]

theorem isBoundedLinear_equationDeriv_and_extension_eq (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k) (t : ℝ) (u : SX) :
    𝒮.configScale.IsBoundedLinear 𝒮.equationScale (k + 1) k (𝒮.equationDeriv t u) ∧
    𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationDeriv t u) = 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationLinear t) +
      𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.equationQuadratic t) (𝒮.configScale.toCompletedLevel (k + 1) u) +
      (𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.equationQuadratic t)).flip (𝒮.configScale.toCompletedLevel (k + 1) u) :=
  isBoundedLinear_and_continuousExtension_eq _ _ _ fun v => by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
      continuousExtension_toCompletedLevel _ _ ((hV.isSmoothFirstOrderPath_linearTerm k).1 t), bilinearExtension_toCompletedLevel _ _ _ (isBoundedBilinear_equationQuadratic hV hk t), ScaledGaugeSliceSystem.equationDeriv, LinearMap.add_apply,
      LinearMap.flip_apply, map_add]

theorem isBoundedLinear_gaugeFixing_and_extension_eq (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k) (t : ℝ) (u : SX) :
    𝒮.configScale.IsBoundedLinear 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixing t u) ∧
    𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixing t u) = 𝒮.configScale.continuousExtension 𝒮.sliceScale (k + 1) k (𝒮.gaugeFixingLinear t) +
      𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.sliceScale (k + 1) (k + 1) k (𝒮.gaugeFixingQuadratic t) (𝒮.configScale.toCompletedLevel (k + 1) u) :=
  isBoundedLinear_and_continuousExtension_eq _ _ _ fun v => by
    simp only [ContinuousLinearMap.add_apply, continuousExtension_toCompletedLevel _ _ ((hV.isSmoothFirstOrderPath_gaugeFixing k).1 t),
      bilinearExtension_toCompletedLevel _ _ _ (isBoundedBilinear_gaugeFixingQuadratic hV hk t), ScaledGaugeSliceSystem.gaugeFixing, LinearMap.add_apply, map_add]

section
variable {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.sliceScale.CompletedLevel k) G}
  {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}

theorem linearizedEquation_apply (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (x v : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒢.linearizedEquation t x v = 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationLinear t) v +
      𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.equationQuadratic t) x v +
      𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.equationQuadratic t) v x := by
  unfold ParametrizedGaugeSystem.linearizedEquation
  rw [show 𝒢.fieldEquation t = fun y => 𝒮.equationScale.toCompletedLevel k (𝒮.equationConst t) + 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationLinear t) y +
    𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.equationQuadratic t) y y from funext (hR.fieldEquation_eq t), fderiv_const_add_linear_add_quadratic_apply]

theorem infinitesimalAction_apply (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ)
    (x : 𝒮.configScale.CompletedLevel (k + 1)) (ξ : 𝒮.infinitesimalScale.CompletedLevel (k + 2)) :
    𝒢.infinitesimalAction t x ξ = 𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configAction
      (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.ofInfinitesimalGauge ξ) x + 𝒮.infinitesimalScale.continuousExtension 𝒮.configScale (k + 2) (k + 1) (𝒮.infinitesimalAction t 0) ξ := by
  rw [infinitesimalAction_eq hV hk hR, (isBoundedLinear_infinitesimalAction_and_extension_eq hV hk t 0).2]
  simp

theorem fieldEquation_toCompletedLevel (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (u : SX) :
    𝒢.fieldEquation t (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.equationScale.toCompletedLevel k (𝒮.equation t u) := by
  rw [hR.fieldEquation_eq, continuousExtension_toCompletedLevel _ _ ((hV.isSmoothFirstOrderPath_linearTerm k).1 t), bilinearExtension_toCompletedLevel _ _ _ (isBoundedBilinear_equationQuadratic hV hk t), ScaledGaugeSliceSystem.equation, map_add, map_add]

theorem linearizedEquation_toCompletedLevel (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (u : SX) :
    𝒢.linearizedEquation t (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.equationDeriv t u) := by
  rw [(isBoundedLinear_equationDeriv_and_extension_eq hV hk t u).2]
  ext v
  rw [linearizedEquation_apply hR]
  simp
end
end RealizationFormulas
end MonopoleEquations
