import MonopoleEquations.ThickenedFiniteIndexSystems.RealizationTrivialAction
open scoped Topology ContDiff
noncomputable section
namespace MonopoleEquations
namespace ThickeningRealizationConditions

theorem contDiff_exp {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] :
    ContDiff ℝ ∞ (NormedSpace.exp : 𝔸 → 𝔸) :=
  contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt

section
variable {SX SY SL SA ST SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N : ℕ}
  {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {Θ : ThickeningData SX SY SA SW SP N} {k : ℕ} {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G} {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}
  {O₀ : Set (ℝ × 𝒮.configScale.CompletedLevel (k + 1))} {ε : ℝ} {r : ℕ}
  {T : EquivariantKernelBundle (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) G (Θ.ExtendedLevel k) (Θ.targetScale.CompletedLevel k)}

theorem contDiff_val_comp_expMap (hR : 𝒮.IsLevelCompletion k J 𝒢 val) : ContDiff ℝ ∞ fun ξ => val (𝒢.expMap ξ) := by
  have h : (fun ξ => val (𝒢.expMap ξ)) = fun ξ => (NormedSpace.exp (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale (k + 2) (k + 2) (k + 2)
      𝒮.mul (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.infinitesimalEmbedding ξ))) (𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one) := by
    funext ξ; rw [hR.expMap_eq_exp]; rfl
  rw [h]
  have h1 : ContDiff ℝ ∞ fun ξ => NormedSpace.exp (𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale (k + 2) (k + 2) (k + 2)
      𝒮.mul (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.infinitesimalEmbedding ξ)) :=
    contDiff_exp.comp ((𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale (k + 2) (k + 2) (k + 2) 𝒮.mul).contDiff.comp
      (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.infinitesimalEmbedding).contDiff)
  exact h1.clm_apply contDiff_const

theorem contDiff_extensionAction_comp_expMap (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T) :
    ContDiff ℝ ∞ fun ξ => (T.extensionAction (𝒢.expMap ξ) : Θ.ExtendedLevel k →L[ℝ] Θ.ExtendedLevel k) := by
  have h : (fun ξ => (T.extensionAction (𝒢.expMap ξ) : Θ.ExtendedLevel k →L[ℝ] Θ.ExtendedLevel k)) = fun ξ =>
      ContinuousLinearMap.prodMapL ℝ _ _ _ _
        (𝒮.algebraScale.bilinearExtension Θ.sectionScale Θ.sectionScale (k + 2) (k + 1) (k + 1) Θ.sectionRep (val (𝒢.expMap ξ)),
          ContinuousLinearMap.id ℝ (RealCoordinateSpace N × RealCoordinateSpace N)) := by
    funext ξ
    refine ContinuousLinearMap.ext fun x => ?_
    rw [ContinuousLinearMap.prodMapL_apply]
    show T.extensionAction (𝒢.expMap ξ) x = _
    rw [hT.extensionAction_eq]
    rfl
  rw [h]
  have hA : ContDiff ℝ ∞ fun ξ => 𝒮.algebraScale.bilinearExtension Θ.sectionScale Θ.sectionScale (k + 2) (k + 1) (k + 1) Θ.sectionRep (val (𝒢.expMap ξ)) :=
    (𝒮.algebraScale.bilinearExtension Θ.sectionScale Θ.sectionScale (k + 2) (k + 1) (k + 1) Θ.sectionRep).contDiff.comp (contDiff_val_comp_expMap hR)
  have hB : ContDiff ℝ ∞ fun ξ => (𝒮.algebraScale.bilinearExtension Θ.sectionScale Θ.sectionScale (k + 2) (k + 1) (k + 1) Θ.sectionRep (val (𝒢.expMap ξ)),
      ContinuousLinearMap.id ℝ (RealCoordinateSpace N × RealCoordinateSpace N)) := hA.prodMk contDiff_const
  exact (ContinuousLinearMap.prodMapL ℝ (Θ.sectionScale.CompletedLevel (k + 1)) (Θ.sectionScale.CompletedLevel (k + 1)) (RealCoordinateSpace N × RealCoordinateSpace N)
    (RealCoordinateSpace N × RealCoordinateSpace N)).contDiff.comp hB

theorem contDiff_targetAction_comp_expMap (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (hT : Θ.IsCompletion 𝒮 k 𝒢 val O₀ ε r T) :
    ContDiff ℝ ∞ fun ξ => (T.targetAction (𝒢.expMap ξ) : Θ.targetScale.CompletedLevel k →L[ℝ] Θ.targetScale.CompletedLevel k) := by
  have h : (fun ξ => (T.targetAction (𝒢.expMap ξ) : Θ.targetScale.CompletedLevel k →L[ℝ] Θ.targetScale.CompletedLevel k)) = fun ξ =>
      𝒮.algebraScale.bilinearExtension Θ.targetScale Θ.targetScale (k + 2) k k Θ.targetRep (val (𝒢.expMap ξ)) := by
    funext ξ
    refine ContinuousLinearMap.ext fun x => ?_
    show T.targetAction (𝒢.expMap ξ) x = _
    rw [hT.targetAction_eq]
  rw [h]
  exact (𝒮.algebraScale.bilinearExtension Θ.targetScale Θ.targetScale (k + 2) k k Θ.targetRep).contDiff.comp (contDiff_val_comp_expMap hR)

end
end ThickeningRealizationConditions
end MonopoleEquations
