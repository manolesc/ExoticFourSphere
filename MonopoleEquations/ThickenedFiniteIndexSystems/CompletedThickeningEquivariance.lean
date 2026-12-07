import MonopoleEquations.ThickenedFiniteIndexSystems.CompletedThickeningAction
open scoped Topology ContDiff RealInnerProductSpace
open Set
noncomputable section
namespace MonopoleEquations
open InnerProductScale
namespace CompletedThickeningFiniteIndex

variable {SX SY SL SA ST SW SP : Type} [AddCommGroup SX] [Module ℝ SX] [AddCommGroup SY] [Module ℝ SY]
  [AddCommGroup SL] [Module ℝ SL] [AddCommGroup SA] [Module ℝ SA] [AddCommGroup ST] [Module ℝ ST]
  [AddCommGroup SW] [Module ℝ SW] [AddCommGroup SP] [Module ℝ SP] {N : ℕ}
  (Θ : ThickeningData SX SY SA SW SP N) (𝒮 : ScaledGaugeSystem SX SY SL SA ST) (k : ℕ) [Fact ContinuousExtensionProperties] [Fact SmoothLiftCalculus]

theorem kernelOperator_gaugeAction_eq_targetRep (hΘ : Θ.IsAdmissible 𝒮) (t : ℝ) (g : SA) (hg : g ∈ 𝒮.gaugeGroup) (u : SX)
    (p : SW × RealCoordinateSpace N × RealCoordinateSpace N) :
    Θ.kernelOperator t (𝒮.gaugeAction t g u) (Θ.sectionRep g p.1, p.2) = Θ.targetRep g (Θ.kernelOperator t u p) := by
  have hU : ∀ i, Θ.thickeningSection i t (𝒮.gaugeAction t g u) = Θ.targetRep g (Θ.thickeningSection i t u) := fun i => (hΘ.correction_equivariant i t g hg u).1
  simp only [ThickeningData.kernelOperator, hΘ.operator_equivariant t g hg, hU, map_sub, map_sum, map_smul]

theorem perturbation_gaugeAction_eq_equationRep (hΘ : Θ.IsAdmissible 𝒮) (t : ℝ) (g : SA) (hg : g ∈ 𝒮.gaugeGroup) (u : SX)
    (p : SW × RealCoordinateSpace N × RealCoordinateSpace N) :
    Θ.perturbation t (𝒮.gaugeAction t g u) (Θ.sectionRep g p.1, p.2) = 𝒮.equationRep g (Θ.perturbation t u p) := by
  have hU : ∀ i, Θ.thickeningEquationSection i t (𝒮.gaugeAction t g u) = 𝒮.equationRep g (Θ.thickeningEquationSection i t u) := fun i => (hΘ.correction_equivariant i t g hg u).2
  simp only [ThickeningData.perturbation, hΘ.embedding_equivariant, hU, map_add, map_sum, map_smul]

theorem continuous_completedKernelOperator (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (t : ℝ) : Continuous fun x => completedKernelOperator Θ 𝒮 k t x :=
  (ContDiff.comp (g := fun z : ℝ × 𝒮.configScale.CompletedLevel (k + 1) => completedKernelOperator Θ 𝒮 k z.1 z.2)
      (f := fun x : 𝒮.configScale.CompletedLevel (k + 1) => (t, x)) (contDiff_completedKernelOperator Θ 𝒮 k hΘ hk)
      (contDiff_const.prodMk contDiff_id)).continuous

theorem continuous_completedEvaluation (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (t : ℝ) : Continuous fun x => completedEvaluation Θ 𝒮 k t x :=
  (ContDiff.comp (g := fun z : ℝ × 𝒮.configScale.CompletedLevel (k + 1) => completedEvaluation Θ 𝒮 k z.1 z.2)
      (f := fun x : 𝒮.configScale.CompletedLevel (k + 1) => (t, x)) (contDiff_completedEvaluation Θ 𝒮 k hΘ hk)
      (contDiff_const.prodMk contDiff_id)).continuous

theorem continuous_completedKernelOperator_action (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (t : ℝ) :
    Continuous fun q : 𝒮.algebraScale.CompletedLevel (k + 2) × 𝒮.configScale.CompletedLevel (k + 1) × Θ.ExtendedLevel k =>
      completedKernelOperator Θ 𝒮 k t (completedAlgebraConfigAction 𝒮 k t q.1 q.2.1) (thickeningAction Θ 𝒮 k q.1 q.2.2) :=
  ((continuous_completedKernelOperator Θ 𝒮 k hΘ hk t).comp (continuous_completedAlgebraConfigAction 𝒮 k t continuous_fst
    (continuous_fst.comp continuous_snd))).clm_apply
    (continuous_thickeningAction Θ 𝒮 k continuous_fst (continuous_snd.comp continuous_snd))

theorem continuous_targetRep_completedKernelOperator (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (t : ℝ) :
    Continuous fun q : 𝒮.algebraScale.CompletedLevel (k + 2) × 𝒮.configScale.CompletedLevel (k + 1) × Θ.ExtendedLevel k =>
      𝒮.algebraScale.bilinearExtension Θ.targetScale Θ.targetScale (k + 2) k k Θ.targetRep q.1 (completedKernelOperator Θ 𝒮 k t q.2.1 q.2.2) :=
  ((𝒮.algebraScale.bilinearExtension Θ.targetScale Θ.targetScale (k + 2) k k Θ.targetRep).continuous.comp continuous_fst).clm_apply
    (((continuous_completedKernelOperator Θ 𝒮 k hΘ hk t).comp (continuous_fst.comp continuous_snd)).clm_apply
      (continuous_snd.comp continuous_snd))

theorem continuous_completedEvaluation_action (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (t : ℝ) :
    Continuous fun q : 𝒮.algebraScale.CompletedLevel (k + 2) × 𝒮.configScale.CompletedLevel (k + 1) × Θ.ExtendedLevel k =>
      completedEvaluation Θ 𝒮 k t (completedAlgebraConfigAction 𝒮 k t q.1 q.2.1) (thickeningAction Θ 𝒮 k q.1 q.2.2) :=
  ((continuous_completedEvaluation Θ 𝒮 k hΘ hk t).comp (continuous_completedAlgebraConfigAction 𝒮 k t continuous_fst
    (continuous_fst.comp continuous_snd))).clm_apply
    (continuous_thickeningAction Θ 𝒮 k continuous_fst (continuous_snd.comp continuous_snd))

theorem continuous_equationRep_completedEvaluation (hΘ : Θ.IsAdmissible 𝒮) (hk : 7 ≤ k) (t : ℝ) :
    Continuous fun q : 𝒮.algebraScale.CompletedLevel (k + 2) × 𝒮.configScale.CompletedLevel (k + 1) × Θ.ExtendedLevel k =>
      𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationRep q.1 (completedEvaluation Θ 𝒮 k t q.2.1 q.2.2) :=
  ((𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationRep).continuous.comp continuous_fst).clm_apply
    (((continuous_completedEvaluation Θ 𝒮 k hΘ hk t).comp (continuous_fst.comp continuous_snd)).clm_apply
      (continuous_snd.comp continuous_snd))

theorem completedKernelOperator_equivariant_of_mem_closure (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hΘ : Θ.IsAdmissible 𝒮) (t : ℝ) :
    ∀ a ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup), ∀ x ξ,
      completedKernelOperator Θ 𝒮 k t (completedAlgebraConfigAction 𝒮 k t a x) (thickeningAction Θ 𝒮 k a ξ) =
        𝒮.algebraScale.bilinearExtension Θ.targetScale Θ.targetScale (k + 2) k k Θ.targetRep a (completedKernelOperator Θ 𝒮 k t x ξ) := by
  have hbP : 𝒮.algebraScale.IsBoundedBilinear Θ.targetScale Θ.targetScale (k + 2) k k Θ.targetRep := (hΘ.isTameBilinear_targetRep (k + 2) k (by omega) (by omega)).1
  refine eq_on_closure_prod_of_denseRange _ _ (continuous_completedKernelOperator_action Θ 𝒮 k hΘ hk t) (continuous_targetRep_completedKernelOperator Θ 𝒮 k hΘ hk t) _
    (𝒮.configScale.toCompletedLevel (k + 1)) (smoothPointInclusion Θ k) (denseRange_toCompletedLevel _ _) (denseRange_smoothPointInclusion Θ k) ?_
  rintro _ ⟨g, hg, rfl⟩ u p
  rw [completedAlgebraConfigAction_toCompletedLevel 𝒮 k hV hk, thickeningAction_smoothPointInclusion Θ 𝒮 k hΘ hk, completedKernelOperator_smoothPointInclusion Θ 𝒮 k hΘ hk, completedKernelOperator_smoothPointInclusion Θ 𝒮 k hΘ hk,
    bilinearExtension_toCompletedLevel _ _ _ _ hbP, kernelOperator_gaugeAction_eq_targetRep Θ 𝒮 hΘ t g hg u p]

theorem completedEvaluation_equivariant_of_mem_closure (hV : 𝒮.IsAdmissible) (hk : 7 ≤ k) (hΘ : Θ.IsAdmissible 𝒮) (t : ℝ) :
    ∀ a ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup), ∀ x ξ,
      completedEvaluation Θ 𝒮 k t (completedAlgebraConfigAction 𝒮 k t a x) (thickeningAction Θ 𝒮 k a ξ) =
        𝒮.algebraScale.bilinearExtension 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationRep a (completedEvaluation Θ 𝒮 k t x ξ) := by
  have hbY : 𝒮.algebraScale.IsBoundedBilinear 𝒮.equationScale 𝒮.equationScale (k + 2) k k 𝒮.equationRep := (hV.equationRep_isTameBilinear (k + 2) k (by omega) (by omega)).1
  refine eq_on_closure_prod_of_denseRange _ _ (continuous_completedEvaluation_action Θ 𝒮 k hΘ hk t) (continuous_equationRep_completedEvaluation Θ 𝒮 k hΘ hk t) _
    (𝒮.configScale.toCompletedLevel (k + 1)) (smoothPointInclusion Θ k) (denseRange_toCompletedLevel _ _) (denseRange_smoothPointInclusion Θ k) ?_
  rintro _ ⟨g, hg, rfl⟩ u p
  rw [completedAlgebraConfigAction_toCompletedLevel 𝒮 k hV hk, thickeningAction_smoothPointInclusion Θ 𝒮 k hΘ hk, completedEvaluation_smoothPointInclusion Θ 𝒮 k hΘ hk, completedEvaluation_smoothPointInclusion Θ 𝒮 k hΘ hk,
    bilinearExtension_toCompletedLevel _ _ _ _ hbY, perturbation_gaugeAction_eq_equationRep Θ 𝒮 hΘ t g hg u p]

theorem completedInnerProduct_invariant_of_mem_closure (hk : 7 ≤ k) (hΘ : Θ.IsAdmissible 𝒮) (t : ℝ) :
    ∀ a ∈ closure (𝒮.algebraScale.toCompletedLevel (k + 2) '' 𝒮.gaugeGroup), ∀ ξ η,
      completedInnerProduct Θ k t (thickeningAction Θ 𝒮 k a ξ) (thickeningAction Θ 𝒮 k a η) = completedInnerProduct Θ k t ξ η := by
  refine eq_on_closure_prod_of_denseRange (fun q => completedInnerProduct Θ k t (thickeningAction Θ 𝒮 k q.1 q.2.1) (thickeningAction Θ 𝒮 k q.1 q.2.2))
    (fun q => completedInnerProduct Θ k t q.2.1 q.2.2) ?_ ?_ _ (smoothPointInclusion Θ k) (smoothPointInclusion Θ k) (denseRange_smoothPointInclusion Θ k) (denseRange_smoothPointInclusion Θ k) ?_
  · exact ((completedInnerProduct Θ k t).continuous.comp (continuous_thickeningAction Θ 𝒮 k continuous_fst
      (continuous_fst.comp continuous_snd))).clm_apply
      (continuous_thickeningAction Θ 𝒮 k continuous_fst (continuous_snd.comp continuous_snd))
  · exact ((completedInnerProduct Θ k t).continuous.comp (continuous_fst.comp continuous_snd)).clm_apply
      (continuous_snd.comp continuous_snd)
  · rintro _ ⟨g, hg, rfl⟩ p q
    simp only
    rw [thickeningAction_smoothPointInclusion Θ 𝒮 k hΘ hk, thickeningAction_smoothPointInclusion Θ 𝒮 k hΘ hk, completedInnerProduct_smoothPointInclusion Θ 𝒮 k hΘ, completedInnerProduct_smoothPointInclusion Θ 𝒮 k hΘ]
    simp only [ThickeningData.innerProduct, hΘ.weight_invariant t g hg]
end CompletedThickeningFiniteIndex
end MonopoleEquations
