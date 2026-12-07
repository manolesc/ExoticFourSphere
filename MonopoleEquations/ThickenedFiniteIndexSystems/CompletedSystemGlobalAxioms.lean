import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedInfinitesimalRepresentation
open scoped Topology ContDiff
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace CompletedRepresentations
section
variable {SX SY SL SA ST : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  {𝒮 : ScaledGaugeSystem SX SY SL SA ST} {k : ℕ} {J : Set ℝ} {G : Type} [Group G]
  {𝒢 : ParametrizedGaugeSystem (𝒮.configScale.CompletedLevel (k + 1)) (𝒮.equationScale.CompletedLevel k) (𝒮.infinitesimalScale.CompletedLevel (k + 2)) (𝒮.infinitesimalScale.CompletedLevel k) G} {val : G → 𝒮.algebraScale.CompletedLevel (k + 2)}

theorem contDiff_comp_expMap (hR : 𝒮.IsLevelCompletion k J 𝒢 val) : ContDiff ℝ ∞ fun ξ => val (𝒢.expMap ξ) := by
  have hexp : ContDiff ℝ ∞ (NormedSpace.exp : (𝒮.algebraScale.CompletedLevel (k + 2) →L[ℝ] 𝒮.algebraScale.CompletedLevel (k + 2)) → _) :=
    AnalyticOnNhd.contDiff fun x _ => NormedSpace.exp_analytic (𝕂 := ℝ) x
  rw [show (fun ξ => val (𝒢.expMap ξ)) = _ from funext hR.expMap_eq_exp]
  unfold ScaledGaugeSystem.expLevel
  exact (hexp.comp ((ContinuousLinearMap.contDiff _).comp (ContinuousLinearMap.contDiff _))).clm_apply
    contDiff_const

theorem contDiff_completedAction (hv : 𝒮.IsAdmissible) :
    ContDiff ℝ ∞ fun q : ℝ × 𝒮.algebraScale.CompletedLevel (k + 2) × 𝒮.configScale.CompletedLevel (k + 1) => completedAction 𝒮 k q.1 q.2.1 q.2.2 := by
  have hN : ContDiff ℝ ∞ fun t => 𝒮.algebraScale.continuousExtension 𝒮.formScale (k + 2) (k + 1) (𝒮.covDeriv t) := (hv.smoothFirstOrder_covariantDeriv (k + 1)).2
  unfold completedAction completedConfigRep completedInhomogeneousTerm
  exact (((ContinuousLinearMap.contDiff _).comp (contDiff_fst.comp contDiff_snd)).clm_apply
    (contDiff_snd.comp contDiff_snd)).add
    (((ContinuousLinearMap.contDiff _).comp ((hN.comp contDiff_fst).clm_apply
      (contDiff_fst.comp contDiff_snd))).clm_apply (contDiff_fst.comp contDiff_snd))

theorem satisfiesGlobalAxioms (hE : ContinuousExtensionProperties) (hV : LevelCompletionExtendsSmoothData) (hv : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hR : 𝒮.IsLevelCompletion k J 𝒢 val) :
    𝒢.SatisfiesGlobalAxioms where
  action_one t x := by
    rw [hR.action_eq, hR.map_one, continuousExtension_toCompletedLevel hE _ _ (isBoundedLinear_covDeriv hv t), hv.covariantDeriv_one, map_one]
    simp only [map_zero, ContinuousLinearMap.zero_apply, add_zero]
    rfl
  action_mul t g h x := by
    rw [action_eq_completedAction hR, action_eq_completedAction hR, action_eq_completedAction hR, hR.map_mul]
    exact completedAction_completedMul_of_mem_closure hE hV hv hk hR t _ (mem_closure_gaugeGroup hR g) _ (mem_closure_gaugeGroup hR h) x
  action_sub t g x y := by rw [hR.action_eq, hR.action_eq, map_sub]; abel
  contDiff_action_zero g := by
    rw [show (fun t => 𝒢.action t g 0) = fun t => completedAction 𝒮 k t (val g) 0 from funext fun t => action_eq_completedAction hR t g 0]
    exact (contDiff_completedAction hv).comp (contDiff_id.prodMk ((contDiff_const (c := val g)).prodMk
      (contDiff_const (c := (0 : 𝒮.configScale.CompletedLevel (k + 1))))))
  expMap_zero := hR.val_injective (by rw [hR.expMap_eq_exp, hR.map_one, map_zero]; unfold ScaledGaugeSystem.expLevel; rw [map_zero, NormedSpace.exp_zero]; rfl)
  contDiff_action_expMap := by
    rw [show (fun z : 𝒮.infinitesimalScale.CompletedLevel (k + 2) × ℝ × 𝒮.configScale.CompletedLevel (k + 1) => 𝒢.action z.2.1 (𝒢.expMap z.1) z.2.2) =
      fun z => completedAction 𝒮 k z.2.1 (val (𝒢.expMap z.1)) z.2.2 from funext fun z => action_eq_completedAction hR _ _ _]
    exact (contDiff_completedAction hv).comp ((contDiff_fst.comp contDiff_snd).prodMk
      (((contDiff_comp_expMap hR).comp contDiff_fst).prodMk (contDiff_snd.comp contDiff_snd)))
  contDiff_equationAction_expMap := by
    rw [show (fun ξ => (𝒢.equationAction (𝒢.expMap ξ) : 𝒮.equationScale.CompletedLevel k →L[ℝ] 𝒮.equationScale.CompletedLevel k)) =
      fun ξ => 𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationRep (val (𝒢.expMap ξ)) from
      funext fun ξ => ContinuousLinearMap.ext fun y => hR.equationAction_eq _ y]
    exact (ContinuousLinearMap.contDiff _).comp (contDiff_comp_expMap hR)
  contDiff_deformationTargetAction_exp := by
    rw [show (fun ξ => (𝒢.gaugeFixingAction (𝒢.expMap ξ) : 𝒮.infinitesimalScale.CompletedLevel k →L[ℝ] 𝒮.infinitesimalScale.CompletedLevel k)) =
      fun ξ => 𝒮.algebraScale.bilinearExtension 𝒮.infinitesimalScale 𝒮.infinitesimalScale (k + 2) k k 𝒮.infinitesimalGaugeRep (val (𝒢.expMap ξ)) from
      funext fun ξ => ContinuousLinearMap.ext fun y => hR.gaugeFixingAction_eq _ y]
    exact (ContinuousLinearMap.contDiff _).comp (contDiff_comp_expMap hR)
  contDiff_fieldEquation := by
    rw [show (fun z : ℝ × 𝒮.configScale.CompletedLevel (k + 1) => 𝒢.fieldEquation z.1 z.2) = fun z => 𝒮.equationScale.toCompletedLevel k (𝒮.constantTerm z.1) +
      𝒮.configScale.continuousExtension 𝒮.equationScale (k + 1) k (𝒮.linearTerm z.1) z.2 + 𝒮.equationScale.inclusion (k + 1) k
        (𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.equationScale (k + 1) (k + 1) (k + 1) (𝒮.quadraticTerm z.1) z.2 z.2) from
      funext fun z => by rw [hR.fieldEquation_eq, bilinearExtension_quadraticTerm_eq_inclusion hE hv hk]]
    exact (((hv.contDiff_constantEquationTerm k).comp contDiff_fst).add (((hv.smoothFirstOrder_linearEquationTerm k).2.comp contDiff_fst).clm_apply contDiff_snd)).add
      ((ContinuousLinearMap.contDiff _).comp ((((hv.contDiff_quadraticTerm (k + 1) (k + 1) (by omega) le_rfl).comp
        contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd))
  fieldEquation_action t x g := by
    rw [action_eq_completedAction hR, hR.equationAction_eq]
    exact fieldEquation_completedAction_of_mem_closure hE hV hv hk hR t _ (mem_closure_gaugeGroup hR g) x
  contDiff_gaugeFixing := by
    rw [show (fun z : ℝ × 𝒮.configScale.CompletedLevel (k + 1) => 𝒢.gaugeFixing z.1 z.2) = fun z => 𝒮.configScale.continuousExtension 𝒮.infinitesimalScale (k + 1) k (𝒮.sliceBaseOperator z.1) +
      𝒮.configScale.bilinearExtension 𝒮.configScale 𝒮.infinitesimalScale (k + 1) (k + 1) k 𝒮.sliceCorrection z.2 from funext fun z => hR.gaugeFixing_eq z.1 z.2]
    exact ((hv.smoothFirstOrder_linearGaugeFixingTerm k).2.comp contDiff_fst).add ((ContinuousLinearMap.contDiff _).comp contDiff_snd)
  gaugeFixing_equivariant t x g v := by
    rw [action_eq_completedAction hR, hR.configurationAction_eq, hR.gaugeFixingAction_eq]
    exact gaugeFixing_completedAction_of_mem_closure hE hV hv hk hR t _ (mem_closure_gaugeGroup hR g) (x, v)
  infinitesimalAction_equivariant g := ⟨ContinuousLinearEquiv.equivOfInverse (completedInfinitesimalRep 𝒮 k (val g)) (completedInfinitesimalRep 𝒮 k (val g⁻¹))
      (fun ξ => (completedInfinitesimalRep_inv_cancel hE hV hv hk hR g ξ).1) (fun ξ => (completedInfinitesimalRep_inv_cancel hE hV hv hk hR g ξ).2), fun t x ξ => by
    rw [ContinuousLinearEquiv.equivOfInverse_apply, action_eq_completedAction hR, hR.configurationAction_eq]
    exact infinitesimalAction_completedAction_of_mem_closure hE hV hv hk hR t _ (mem_closure_gaugeGroup hR g) (x, ξ)⟩
end
end CompletedRepresentations

theorem levelCompletionGlobalAxioms [Fact ContinuousExtensionProperties] [Fact LevelCompletionExtendsSmoothData] : LevelCompletionGlobalAxioms := by
  intro SX SY SL SA ST _ _ _ _ _ _ _ _ _ _ 𝒮 hv k hk J G _ 𝒢 val hR
  exact CompletedRepresentations.satisfiesGlobalAxioms (Fact.out : ContinuousExtensionProperties) (Fact.out : LevelCompletionExtendsSmoothData) hv hk hR

instance instFactLevelCompletionIsAdmissible [Fact ContinuousExtensionProperties] [Fact LevelCompletionExtendsSmoothData] : Fact LevelCompletionGlobalAxioms :=
  ⟨levelCompletionGlobalAxioms⟩
end MonopoleEquations
