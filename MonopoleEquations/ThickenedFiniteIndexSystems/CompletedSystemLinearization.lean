import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedSystemDerivatives
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CompletedSystemRealization
open InnerProductScale

variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {k : ℕ} [Fact ContinuousExtensionProperties]

theorem continuousExtension_infinitesimalAction (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (t : ℝ) (u : SX) :
    𝒮.infinitesimalScale.IsBoundedLinear 𝒮.configScale (k + 2) (k + 1) (𝒮.infinitesimalAction t u) ∧
    𝒮.infinitesimalScale.continuousExtension 𝒮.configScale (k + 2) (k + 1) (𝒮.infinitesimalAction t u) =
      (𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configRep).flip (𝒮.configScale.toCompletedLevel (k + 1) u) ∘L
        𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.infinitesimalEmbedding +
      (𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (k + 1) (k + 2) (k + 1) 𝒮.derivCoupling).flip (𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one) ∘L
        𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covDeriv t) ∘L 𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.infinitesimalEmbedding :=
  isBoundedLinear_and_continuousExtension_eq _ _ _ fun ξ => by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, continuousExtension_toCompletedLevel _ _ (hV.isBoundedLinear_generatorInclusion (k + 2)), continuousExtension_toCompletedLevel _ _ ((hV.smoothFirstOrder_covariantDeriv (k + 1)).1 t),
      bilinearExtension_toCompletedLevel _ _ _ (isBoundedBilinear_configRep hV hk), bilinearExtension_toCompletedLevel _ _ _ (isBoundedBilinear_derivCoupling hV hk), ScaledGaugeSystem.infinitesimalAction, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.flip_apply, map_add]

theorem continuousExtension_linearizedEquation (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (t : ℝ) (u : SX) :
    𝒮.configScale.IsBoundedLinear 𝒮.equationScale (k + 1) k (𝒮.linearizedEquation t u) ∧
    𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearizedEquation t u) = 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm t) +
      𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t) (𝒮.configScale.toCompletedLevel (k + 1) u) +
      (𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t)).flip (𝒮.configScale.toCompletedLevel (k + 1) u) :=
  isBoundedLinear_and_continuousExtension_eq _ _ _ fun v => by
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.flip_apply,
      continuousExtension_toCompletedLevel _ _ ((hV.smoothFirstOrder_linearEquationTerm k).1 t), bilinearExtension_toCompletedLevel _ _ _ (isBoundedBilinear_quadraticTerm hV hk t), ScaledGaugeSystem.linearizedEquation, LinearMap.add_apply,
      LinearMap.flip_apply, map_add]

theorem continuousExtension_sliceOperator (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (t : ℝ) (u : SX) :
    𝒮.configScale.IsBoundedLinear 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceOperator t u) ∧
    𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceOperator t u) = 𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceBaseOperator t) +
      𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.infinitesimalScale (k + 1) (k + 1) k 𝒮.sliceCorrection (𝒮.configScale.toCompletedLevel (k + 1) u) :=
  isBoundedLinear_and_continuousExtension_eq _ _ _ fun v => by
    simp only [ContinuousLinearMap.add_apply, continuousExtension_toCompletedLevel _ _ ((hV.smoothFirstOrder_linearGaugeFixingTerm k).1 t),
      bilinearExtension_toCompletedLevel _ _ _ (isBoundedBilinear_sliceCorrection hV hk), ScaledGaugeSystem.sliceOperator, LinearMap.add_apply, map_add]

section
variable {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G}
  {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}

theorem linearizedEquation_apply_eq (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (x v : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒢.linearizedEquation t x v = 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm t) v +
      𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t) x v +
      𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t) v x := by
  unfold ParametrizedGaugeSystem.linearizedEquation
  rw [show 𝒢.fieldEquation t = fun y => 𝒮.equationScale.toCompletedLevel k (𝒮.constantTerm t) + 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm t) y +
    𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) k (𝒮.quadraticTerm t) y y from funext (hR.fieldEquation_eq t), fderiv_const_add_linear_add_quadratic_apply]

theorem infinitesimalAction_apply_eq (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ)
    (x : 𝒮.configScale.CompletedLevel (k + 1)) (ξ : 𝒮.infinitesimalScale.CompletedLevel (k + 2)) :
    𝒢.infinitesimalAction t x ξ = 𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configRep
      (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.infinitesimalEmbedding ξ) x + 𝒮.infinitesimalScale.continuousExtension 𝒮.configScale (k + 2) (k + 1) (𝒮.infinitesimalAction t 0) ξ := by
  rw [infinitesimalAction_eq hV hk hR, (continuousExtension_infinitesimalAction hV hk t 0).2]
  simp

theorem fieldEquation_toCompletedLevel (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (u : SX) :
    𝒢.fieldEquation t (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.equationScale.toCompletedLevel k (𝒮.equation t u) := by
  rw [hR.fieldEquation_eq, continuousExtension_toCompletedLevel _ _ ((hV.smoothFirstOrder_linearEquationTerm k).1 t), bilinearExtension_toCompletedLevel _ _ _ (isBoundedBilinear_quadraticTerm hV hk t), ScaledGaugeSystem.equation, map_add, map_add]

theorem linearizedEquation_toCompletedLevel (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ) (u : SX) :
    𝒢.linearizedEquation t (𝒮.configScale.toCompletedLevel (k + 1) u) = 𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearizedEquation t u) := by
  rw [(continuousExtension_linearizedEquation hV hk t u).2]
  ext v
  rw [linearizedEquation_apply_eq hR]
  simp
end
end CompletedSystemRealization
end MonopoleEquations
