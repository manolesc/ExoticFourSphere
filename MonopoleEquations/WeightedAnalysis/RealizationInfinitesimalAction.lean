import MonopoleEquations.WeightedAnalysis.RealizationBoundedExtension
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace RealizationFormulas
open InnerProductScale

theorem fderiv_linear_add_bilinear_comp_zero {L A X T : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup A]
    [NormedSpace ℝ A] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup T] [NormedSpace ℝ T]
    (ρ : A →L[ℝ] X →L[ℝ] X) (B : T →L[ℝ] A →L[ℝ] X) (N : A →L[ℝ] T) {V : L → A} {V' : L →L[ℝ] A}
    (hV : HasFDerivAt V V' 0) (x : X) :
    fderiv ℝ (fun ξ => ρ (V ξ) x + B (N (V ξ)) (V ξ)) 0 =
      ρ.flip x ∘L V' + B.flip (V 0) ∘L N ∘L V' + B (N (V 0)) ∘L V' := by
  have hd := (ρ.hasFDerivAt_of_bilinear hV (hasFDerivAt_const x 0)).add
    (B.hasFDerivAt_of_bilinear (N.hasFDerivAt.comp 0 hV) hV)
  rw [(show HasFDerivAt (fun ξ => ρ (V ξ) x + B (N (V ξ)) (V ξ)) _ 0 from hd).fderiv]
  ext η
  simp
  try abel

theorem fderiv_const_add_linear_add_quadratic_apply {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (c : Y) (P : X →L[ℝ] Y) (Q : X →L[ℝ] X →L[ℝ] Y) (x v : X) :
    fderiv ℝ (fun y => c + P y + Q y y) x v = P v + Q x v + Q v x := by
  have hd := ((hasFDerivAt_const c x).add P.hasFDerivAt).add
    (Q.hasFDerivAt_of_bilinear (hasFDerivAt_id x) (hasFDerivAt_id x))
  rw [(show HasFDerivAt (fun y => c + P y + Q y y) _ x from hd).fderiv]
  simp
  try abel

variable {SX SY SL SW SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  {𝒮 : ScaledGaugeSliceSystem SX SY SL SW SA ST} {k : ℕ} [Fact ContinuousExtensionProperties]

theorem bilinearExtension_mul_one (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k) (a : 𝒮.algebraScale.CompletedLevel (k + 2)) :
    𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale (k + 2) (k + 2) (k + 2) 𝒮.mul a (𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one) = a := by
  have h := (isBoundedLinear_and_continuousExtension_eq 𝒮.algebraScale 𝒮.algebraScale (P := LinearMap.id) (j := k + 2) (k := k + 2)
    ((𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale (k + 2) (k + 2) (k + 2) 𝒮.mul).flip (𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one))
    fun u => by
      simp only [ContinuousLinearMap.flip_apply, bilinearExtension_toCompletedLevel _ _ _ (isBoundedBilinear_mul hV hk), (hV.one_mul_and_mul_one u).2,
        LinearMap.id_apply]).2
  have h1 : 𝒮.algebraScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) LinearMap.id = 1 := inclusion_self 𝒮.algebraScale (k + 2)
  rw [h1] at h
  exact (congrArg (fun T : _ →L[ℝ] _ => T a) h).symm

theorem hasFDerivAt_expCompletedLevel_zero (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k) :
    HasFDerivAt (fun ξ => 𝒮.expCompletedLevel (k + 2) (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.ofInfinitesimalGauge ξ))
      (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.ofInfinitesimalGauge) 0 := by
  unfold ScaledGaugeSliceSystem.expCompletedLevel
  have hf := ((𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale (k + 2) (k + 2) (k + 2) 𝒮.mul) ∘L
    (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.ofInfinitesimalGauge)).hasFDerivAt (x := 0)
  have hg : HasFDerivAt (NormedSpace.exp : (𝒮.algebraScale.CompletedLevel (k + 2) →L[ℝ] 𝒮.algebraScale.CompletedLevel (k + 2)) → _)
      (1 : _ →L[ℝ] _) (((𝒮.algebraScale.bilinearExtension 𝒮.algebraScale 𝒮.algebraScale (k + 2) (k + 2) (k + 2) 𝒮.mul) ∘L
        (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.ofInfinitesimalGauge)) 0) := by
    rw [map_zero]; exact hasFDerivAt_exp_zero
  have hc := (hg.comp 0 hf).clm_apply (hasFDerivAt_const (𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one) 0)
  refine hc.congr_fderiv ?_
  ext η
  simp [bilinearExtension_mul_one hV hk]

theorem expCompletedLevel_zero :
    𝒮.expCompletedLevel (k + 2) (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.ofInfinitesimalGauge 0) = 𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one := by
  simp [ScaledGaugeSliceSystem.expCompletedLevel, NormedSpace.exp_zero]

section
variable {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.sliceScale.CompletedLevel k) G}
  {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}

theorem infinitesimalAction_eq (hV : 𝒮.IsWellPosed) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) (t : ℝ)
    (x : 𝒮.configScale.CompletedLevel (k + 1)) :
    𝒢.infinitesimalAction t x = (𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configAction).flip x ∘L
        𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.ofInfinitesimalGauge +
      (𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (k + 1) (k + 2) (k + 1) 𝒮.inhomogeneousTerm).flip (𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one) ∘L
        𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covariantDeriv t) ∘L 𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.ofInfinitesimalGauge := by
  have hfun : (fun ξ => 𝒢.action t (𝒢.expMap ξ) x) = fun ξ =>
      𝒮.algebraScale.bilinearExtension 𝒮.configScale 𝒮.configScale (k + 2) (k + 1) (k + 1) 𝒮.configAction
        (𝒮.expCompletedLevel (k + 2) (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.ofInfinitesimalGauge ξ)) x +
      𝒮.formScale.bilinearExtension 𝒮.algebraScale 𝒮.configScale (k + 1) (k + 2) (k + 1) 𝒮.inhomogeneousTerm
        (𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covariantDeriv t)
          (𝒮.expCompletedLevel (k + 2) (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.ofInfinitesimalGauge ξ)))
        (𝒮.expCompletedLevel (k + 2) (𝒮.infinitesimalScale.continuousExtension 𝒮.algebraScale (k + 2) (k + 2) 𝒮.ofInfinitesimalGauge ξ)) :=
    funext fun ξ => by rw [hR.action_eq, hR.configurationAction_eq, hR.val_expMap]
  have hN : 𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covariantDeriv t) (𝒮.algebraScale.toCompletedLevel (k + 2) 𝒮.one) = 0 := by
    rw [continuousExtension_toCompletedLevel _ _ ((hV.isSmoothFirstOrderPath_covariantDeriv (k + 1)).1 t), hV.covariantDeriv_one, map_zero]
  unfold ParametrizedGaugeSystem.infinitesimalAction
  rw [hfun, fderiv_linear_add_bilinear_comp_zero _ _ _ (hasFDerivAt_expCompletedLevel_zero hV hk) x, expCompletedLevel_zero, hN, map_zero,
    ContinuousLinearMap.zero_comp, add_zero]
end
end RealizationFormulas
end MonopoleEquations
