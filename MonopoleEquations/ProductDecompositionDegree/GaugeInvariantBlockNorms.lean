import MonopoleEquations.ProductDecompositionDegree.BlockNormSmoothExtension
import MonopoleEquations.ProductDecompositionDegree.BlockNormSubrepresentation
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
open BlockNormExtension

set_option maxHeartbeats 1600000 in
theorem existsContinuousBlockNorms_holds [Fact ContinuousExtensionProperties] [Fact LocalOperatorsExist] [Fact BundleCocyclesOrthogonal] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds] [Fact SmoothLiftCalculus]
    [Fact SmoothExtensionClosedUnderOperations] [Fact VolumeDensityRatioWeight] : ExistsContinuousBlockNorms := by
  intro X _ _ _ _ _ _ _ 𝒜 _ r s s₁ V _ _ _ V₁ _ _ _ W _ _ _ S hS Y hY D hD
  obtain ⟨hc, hv⟩ := continuous_blockNorm_extension_and_eq S.path S.extension hS.isSplitWithCircleFactor.isQuaternionicUnitary.1 hS.extension_isAdmissible S.configScale S.realization.isGeometric.configScale_isEquivalentToCoordinateNorm
  have hv' : ∀ t u, S.configScale.smoothExtensionInto (7 + 1) (fun t u => S.extension.blockSqNorms (S.path.metric t) (S.path.configuration t u.1)) t
      (S.configScale.toCompletedLevel (7 + 1) u) = S.extension.blockSqNorms (S.path.metric t) (S.path.configuration t u.1) := hv
  have hd : DenseRange (S.configScale.toCompletedLevel (7 + 1)) := ((Fact.out : ContinuousExtensionProperties) _ S.configScale _ S.configScale 8 8).2.2.1
  have hB : S.jointRepresentation.IrreducibleDecomposition 3 S.blockProjection := hS.extension_isAdmissible.blocks
  have hcn : ∀ β : Fin 3, Continuous fun z : S.configScale.CompletedLevel (7 + 1) =>
      S.configScale.smoothExtensionInto (7 + 1) (fun t u => S.extension.blockSqNorms (S.path.metric t) (S.path.configuration t u.1)) S.time z β := fun β =>
    (continuous_apply β).comp (hc.comp (Continuous.prodMk continuous_const continuous_id))
  obtain ⟨nF, hnF⟩ : ∃ nF : ℝ × S.configScale.CompletedLevel (7 + 1) → Fin 3 → ℝ,
      nF = fun z => S.configScale.smoothExtensionInto (7 + 1) (fun t u => S.extension.blockSqNorms (S.path.metric t) (S.path.configuration t u.1)) z.1 z.2 := ⟨_, rfl⟩
  have hnv : ∀ t u, nF (t, S.configScale.toCompletedLevel (7 + 1) u) = S.extension.blockSqNorms (S.path.metric t) (S.path.configuration t u.1) := by
    intro t u; rw [hnF]; exact hv' t u
  have hcn' : ∀ β : Fin 3, Continuous fun z : S.configScale.CompletedLevel (7 + 1) => nF (S.time, z) β := by
    intro β; rw [hnF]; exact hcn β
  refine ⟨nF, hnF ▸ hc, hnv, fun z => ?_⟩
  obtain ⟨p, hp, hO⟩ := hD.openSet_eq_inner_projection_gt
  have hg1 : Continuous fun z : S.configScale.CompletedLevel (7 + 1) => p (Y.configEquiv z).1 :=
    p.continuous.comp (continuous_fst.comp Y.configEquiv.continuous)
  have hg2 : Continuous fun z : S.configScale.CompletedLevel (7 + 1) => (Y.configEquiv z).2.2 :=
    continuous_snd.comp (continuous_snd.comp Y.configEquiv.continuous)
  have k1 : ∀ z, D.factorInner (p (Y.configEquiv z).1) (p (Y.configEquiv z).1) =
      nF (S.time, z) 1 := by
    refine eq_of_denseRange_of_continuous hd ((D.factorInner.continuous.comp hg1).clm_apply hg1) (hcn' 1) fun u => ?_
    obtain ⟨v, hv1, hv2⟩ := hY.configEquiv_subsystem_extends u
    obtain ⟨v', hv'1, hv'2⟩ := hp v
    have e2 : (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).1 = S.subConfigScale.toCompletedLevel (7 + 1) v := hv2
    rw [e2, hv'2, hD.isLinearData.subtheoryInner_extends_l2 v' v', one_mul, hnv S.time u]
    unfold BlockWeightedExtension.blockSqNorms
    congr 1
    funext a x
    show ⟪v'.1 a x, v'.1 a x⟫ = ‖S.blockProjection 1 (u.1 a x).snd‖ ^ 2
    by_cases hx : x ∈ 𝒜.chartTarget a
    · rw [hv'1 a hx]
      dsimp only
      rw [hv1 a hx]
      dsimp only
      rw [inner_self_sumMap_eq_norm_sq_add]
      simp only [ContinuousLinearMap.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add]
      have e : (orthogonalSumMap (oneFormMap (InfinitesimalGaugeAlgebra.restrict S.factorMap)) S.reducedProjection (u.1 a x)).snd = S.reducedProjection (u.1 a x).snd := by
        simp [orthogonalSumMap, orthogonalSumProd, orthogonalSumSnd]
      rw [e]
      exact congrArg (· ^ 2) (norm_subrepresentation_proj_one_eq hS.isSplitWithCircleFactor.isSubrepresentation_base hB hS.inclusion_comp_projection_eq_blockProjection.1 _)
    · rw [apply_eq_zero_of_notMem_chartTarget v' hx, apply_eq_zero_of_notMem_chartTarget u hx]
      simp
  have k2 : ∀ z, D.spinorInner (Y.configEquiv z).2.2 (Y.configEquiv z).2.2 =
      nF (S.time, z) 2 := by
    refine eq_of_denseRange_of_continuous hd ((D.spinorInner.continuous.comp hg2).clm_apply hg2) (hcn' 2) fun u => ?_
    obtain ⟨w, hw1, hw2⟩ := hY.configEquiv_passive_extends u
    have e2 : (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).2.2 = Y.passivePositiveScale.toCompletedLevel (7 + 1) w := hw2
    rw [e2, hD.isLinearData.passiveInner_extends_l2 w w, one_mul, hnv S.time u]
    unfold BlockWeightedExtension.blockSqNorms
    congr 1
    funext a x
    show ⟪w.1 a x, w.1 a x⟫ = ‖S.blockProjection 2 (u.1 a x).snd‖ ^ 2
    by_cases hx : x ∈ 𝒜.chartTarget a
    · rw [hw1 a hx]
      dsimp only
      rw [real_inner_self_eq_norm_sq, norm_retract_eq_norm_proj_two hS.isSplitWithCircleFactor.isSubrepresentation_complement hS.inclusion_comp_projection_eq_blockProjection.2]
    · rw [apply_eq_zero_of_notMem_chartTarget w hx, apply_eq_zero_of_notMem_chartTarget u hx]
      simp
  refine ⟨?_, k2 z⟩
  rw [hO]
  show S.profile.saturationPoint < D.factorInner (p (Y.configEquiv z).1) (p (Y.configEquiv z).1) ↔ _
  rw [k1 z]

instance instFactGaugeInvariantNorm
    [Fact ContinuousExtensionProperties] [Fact LocalOperatorsExist] [Fact BundleCocyclesOrthogonal] [Fact ExistsCoordinateScale] [Fact CoordinateScaleDifferentialBounds] [Fact SmoothLiftCalculus]
    [Fact SmoothExtensionClosedUnderOperations] [Fact VolumeDensityRatioWeight] : Fact ExistsContinuousBlockNorms := ⟨existsContinuousBlockNorms_holds⟩
end MonopoleEquations
