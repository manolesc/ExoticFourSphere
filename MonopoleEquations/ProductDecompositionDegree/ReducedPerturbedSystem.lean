import MonopoleEquations.ProductDecompositionDegree.ZeroSetReductionBasic
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ZeroSetReduction

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X}
  {r s s₁ : ℕ} {V V₁ W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

set_option maxHeartbeats 1600000 in
theorem reducedPerturbedSystem_valid [Fact RealizationPerturbationAdmissible] (S : CoupledTheoryData r s s₁ V V₁ W 𝒜) (hS : S.IsAdmissible) :
    (S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain).IsAdmissible :=
  (((Fact.out : RealizationPerturbationAdmissible) X 𝒜 r s₁ V₁ S.reducedRep hS.isSplitWithCircleFactor.isQuaternionicUnitary.2.1 S.reducedBundle S.reducedPath S.reducedTimeSet S.reducedRealization S.pointwisePerturbation hS.pointwisePerturbation_isEquivariant.1).2
    S.reducedDomain hS.reducedDomain_isAdmissible.1).2.2.isAdmissible

set_option maxHeartbeats 1600000 in
theorem mem_zeroNeighborhood_of_mem_zeroSet [Fact RealizationPerturbationAdmissible] [Fact RealizationZerosProperties] (S : CoupledTheoryData r s s₁ V V₁ W 𝒜) (hS : S.IsAdmissible) (Y : S.CompletedSpaceSplitting)
    (D : Y.ComponentData) (hD : Y.IsCompatibleData D) (hO : D.IsInvariantOpen (S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain) S.reducedTime) (y : S.subConfigScale.CompletedLevel (7 + 1))
    (hy : (S.reducedTime, y) ∈ (S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain).zeroSet) : y ∈ D.zeroNeighborhood := by
  have hv₁ := reducedPerturbedSystem_valid S hS
  have hZ := (Fact.out : RealizationZerosProperties) X 𝒜 r s₁ V₁ S.reducedRep hS.isSplitWithCircleFactor.isQuaternionicUnitary.2.1 S.reducedBundle S.reducedPath S.reducedTimeSet S.reducedRealization S.pointwisePerturbation hS.pointwisePerturbation_isEquivariant.1
    S.reducedDomain hS.reducedDomain_isAdmissible.1
  obtain ⟨γ, u, hγ⟩ := hZ.2.1 _ hy
  have e : (S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain).action S.reducedTime γ y = S.reducedRealization.scaledSystem.configScale.toCompletedLevel (7 + 1) u := hγ
  have hz' := mem_zeroSet_action _ hv₁ S.reducedTime y γ hy
  rw [e] at hz'
  obtain ⟨-, hzero, -⟩ := (hZ.1 _ _).1 hz'
  have hsol : S.reducedMetric.IsSolution (S.reducedPath.coupling S.reducedTime) 0 (S.reducedPath.configuration S.reducedTime u.1) :=
    isSol_of_isPerturbedSol_zero _ _ _ _ _ hS.perturbation_eqOnTargets_zero.2 hS.pointwisePerturbation_isEquivariant.2 hzero.2
  have hlow := (hS.irreducible_and_saturationPoint_lt_of_isSolution_sub _ hsol).2
  have hu : S.reducedRealization.scaledSystem.configScale.toCompletedLevel (7 + 1) u ∈ D.zeroNeighborhood := by
    obtain ⟨p, hp, hO₁⟩ := hD.openSet_eq_inner_projection_gt
    rw [hO₁]
    show S.profile.saturationPoint < D.factorInner (p _) (p _)
    obtain ⟨w, hw, hpw⟩ := hp u
    rw [hpw, hD.isLinearData.subtheoryInner_extends_l2 w w, one_mul]
    calc S.profile.saturationPoint < _ := hlow
      _ = S.metric.frameGeometry.integral (fun a x => ‖S.reducedActiveProjection ((u.1 a x).snd)‖ ^ 2) := integral_congr_frames S.reducedMetric.frameGeometry S.metric.frameGeometry (fun a => hS.frame_eqOnTargets.1 a) _
      _ = S.metric.frameGeometry.integral (fun a x => ⟪w.1 a x, w.1 a x⟫) := integral_congr_eqOnTargets _ _ _ fun a x hx => by
        simp only [hw a hx]; exact (inner_self_orthogonalSumMap_zero_left _ _).symm
  rw [← action_inv_action _ hv₁ S.reducedTime y γ, e]
  exact hO.2 _ _ hu

set_option maxHeartbeats 1600000 in
theorem splitting_apply_mem_of_smooth_mem_zeroSet [Fact RealizationPerturbationAdmissible] [Fact OrientedCompletionRealizationZeroSet] [Fact ExistsContinuousBlockNorms] [Fact InterpolationSolutionsRescaleAndRestrict] [Fact WeightedSolutionRescalesToUnweighted] [Fact LevelCompletionGaugeRegularity]
    [Fact ScaledSystemValid] [Fact GeometricIrreducibleIff] [ConnectedSpace X] (S : CoupledTheoryData r s s₁ V V₁ W 𝒜) (hS : S.IsAdmissible) (Y : S.CompletedSpaceSplitting)
    (hY : Y.IsCompatible) (D : Y.ComponentData) (hD : Y.IsCompatibleData D) (u : S.bundle.configCocycle.smoothSections)
    (hxu : (S.time, S.configScale.toCompletedLevel (7 + 1) u) ∈ (CoupledTheoryData.CompletedSpaceSplitting.jointGaugeSystem S).zeroSet) :
    (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).1 ∈ D.zeroNeighborhood ∧ (S.reducedTime, (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).1) ∈ (S.reducedRealization.perturbedSystem S.pointwisePerturbation S.reducedDomain).domain ∧
      D.spinorInner (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).2.2 (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).2.2 < D.profileBound := by
  have hPv : S.jointRepresentation.IsQuaternionicUnitary := hS.isSplitWithCircleFactor.isQuaternionicUnitary.1
  have hPv₁ : S.reducedRep.IsQuaternionicUnitary := hS.isSplitWithCircleFactor.isQuaternionicUnitary.2.1
  have hE := (Fact.out : OrientedCompletionRealizationZeroSet) X 𝒜 r s V S.jointRepresentation hPv S.bundle S.path S.extension S.timeSet S.realization hS.extension_isAdmissible
  obtain ⟨-, hdom, hsolE, -⟩ := (hE.2.1 _ _).1 hxu
  have hsol0 : S.extension.IsSolution S.metric (S.path.coupling S.time) 0 (S.path.configuration S.time u.1) := isSol_zero_of_eqOn_zero _ _ _ _ _ hS.perturbation_eqOnTargets_zero.1 hsolE
  obtain ⟨n, hn⟩ : ∃ n : Fin 3 → ℝ, n = S.extension.blockSqNorms S.metric (S.path.configuration S.time u.1) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℝ, w = S.extension.blockWeight n := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : 𝒜.LocalFamily V, Φ = fun a x => S.extension.sqrtWeightOperator n ((S.path.configuration S.time u.1).matterField a x) := ⟨_, rfl⟩
  have hc0 : S.profile.transitionPoint < n 1 := by rw [hn]; exact hS.transitionPoint_lt_blockSqNorms_of_isSolution _ hsol0 hdom
  have hJ := (Fact.out : InterpolationSolutionsRescaleAndRestrict) X 𝒜 r s V S.jointRepresentation S.blockProjection S.profile S.normDomain S.bundle S.metric (S.path.coupling S.time) (S.path.configuration S.time u.1) hPv
    hS.extension_isAdmissible.blocks hsol0 n hn w hw Φ hΦ
  obtain ⟨-, -, -, hw2, h5, -, -, h8, h9, -, h11⟩ := hJ
  obtain ⟨hn2, hw1⟩ := h5 hc0.le
  have flt := S.profile.thresholds_pos_lt
  have hw2' : w 2 = 0 := hw2 (by rw [hn2]; linarith [flt.1, flt.2.1, flt.2.2.1])
  have hw0 : w 0 = 1 := by rw [hw]; rfl
  have hres := h11 s₁ V₁ S.reducedRep S.factorMap S.reducedInclusion S.reducedProjection S.reducedBundle S.reducedMetric 1 2 hPv₁ hS.isSplitWithCircleFactor.isSubrepresentation_base hS.isRestriction_and_liftedTransition_eq.1 hS.frame_eqOnTargets.1
    (Or.inl ⟨rfl, rfl⟩) hS.inclusion_comp_projection_eq_blockProjection.1 hw2'
  have hr1 : S.reducedMetric.IsSolution (S.reducedPath.coupling S.reducedTime) 0 (Configuration.restrict S.factorMap S.reducedProjection ⟨(S.path.configuration S.time u.1).potential, Φ⟩) := by
    rw [hS.reducedCoupling_eq_coupling_comp_inclusion]; exact hres.1
  have hs1 := hS.irreducible_and_saturationPoint_lt_of_isSolution_sub _ hr1
  have hEP := (@Fact.out WeightedSolutionRescalesToUnweighted _) S.metric S.extension hPv hS.extension_isAdmissible.blocks hS.extension_isAdmissible.weight_nonneg
  have h10 : S.blockProjection 1 * S.blockProjection 0 = 0 := hEP.1 (1 : Fin 3) (0 : Fin 3) (show (1 : Fin 3) ≠ 0 by decide)
  have h01 : S.blockProjection 0 * S.blockProjection 1 = 0 := hEP.1 (0 : Fin 3) (1 : Fin 3) (show (0 : Fin 3) ≠ 1 by decide)
  have h11' : S.blockProjection 1 * S.blockProjection 1 = S.blockProjection 1 := (hS.extension_isAdmissible.blocks.isEquivariantProjection (1 : Fin 3)).1
  have hb := norm_apply_proj_apply_eq_norm_proj S.reducedInclusion S.reducedProjection (S.blockProjection 0) (S.blockProjection 1) hS.isSplitWithCircleFactor.isSubrepresentation_base.inner_incl_eq_inner_proj hS.isSplitWithCircleFactor.isSubrepresentation_base.proj_incl hS.inclusion_comp_projection_eq_blockProjection.1 h10 h01 h11'
  have key : S.profile.saturationPoint < n 1 := by
    calc S.profile.saturationPoint < _ := hs1.2
      _ = S.metric.frameGeometry.integral fun a x => ‖S.blockProjection 1 (Φ a x)‖ ^ 2 := by
        rw [integral_congr_frames S.reducedMetric.frameGeometry S.metric.frameGeometry (fun a => hS.frame_eqOnTargets.1 a)]
        congr 1; funext a x; exact congrArg (· ^ 2) (hb (Φ a x))
      _ = w 1 * n 1 := h9 1
      _ ≤ n 1 := by
        rw [hw1]; have := (S.profile.increasingCutoff_mem_unitInterval (n 1)).2.1
        nlinarith [flt.1, flt.2.1, flt.2.2.1]
  have hw1' : w 1 = 1 := hw1.trans ((S.profile.increasingCutoff_mem_unitInterval (n 1)).2.2.2 key.le)
  obtain ⟨nf, -, hnf, hnz⟩ := (Fact.out : ExistsContinuousBlockNorms) X 𝒜 ‹_› r s s₁ V V₁ W S hS Y hY D hD
  have hnn : nf (S.time, S.configScale.toCompletedLevel (7 + 1) u) = n := (hnf S.time u).trans hn.symm
  refine ⟨(hnz _).1.2 (by rw [hnn]; exact key), ?_, ?_⟩
  · obtain ⟨v, hv, hav⟩ := hY.configEquiv_subsystem_extends u
    have hav' : (Y.configEquiv (S.configScale.toCompletedLevel (7 + 1) u)).1 = S.subConfigScale.toCompletedLevel (7 + 1) v := hav
    rw [hav']
    have hval₁ := (Fact.out : ScaledSystemValid) X 𝒜 r s₁ V₁ S.reducedRep hPv₁ S.reducedBundle S.reducedPath S.reducedRealization.scaledSystem S.reducedRealization.isGeometric
    have hG := (Fact.out : LevelCompletionGaugeRegularity) _ _ _ _ _ S.reducedRealization.scaledSystem hval₁ 7 (by norm_num) S.reducedTimeSet S.reducedRealization.gaugeGroup S.reducedRealization.gaugeSystem
      S.reducedRealization.gaugeGroupValue S.reducedRealization.isLevelCompletion
    have hA' : 𝒜.EqOnTargets (Configuration.restrict S.factorMap S.reducedProjection ⟨(S.path.configuration S.time u.1).potential, Φ⟩).potential (S.reducedPath.configuration S.reducedTime v.1).potential := by
      intro a x hx
      show pullbackTensorMap 1 (InfinitesimalGaugeAlgebra.restrict S.factorMap) (S.path.referencePotential S.time a x + (u.1 a x).fst) = S.reducedPath.referencePotential S.reducedTime a x + (v.1 a x).fst
      rw [map_add, hv a hx, orthogonalSumMap_fst, ← (hS.restrict_referencePotential_eq_reduced a x hx).1]; rfl
    have hΦ' : 𝒜.EqOnTargets (Configuration.restrict S.factorMap S.reducedProjection ⟨(S.path.configuration S.time u.1).potential, Φ⟩).matterField (S.reducedPath.configuration S.reducedTime v.1).matterField := by
      intro a x hx
      show S.reducedProjection (Φ a x) = (v.1 a x).snd
      rw [hv a hx, orthogonalSumMap_snd]
      exact apply_eq_of_projections_eq S.reducedInclusion S.reducedProjection (S.blockProjection 0) (S.blockProjection 1) hS.isSplitWithCircleFactor.isSubrepresentation_base.proj_incl hS.inclusion_comp_projection_eq_blockProjection.1 _ _
        (by rw [h8 0 a x, hw0, Real.sqrt_one, one_smul]; try rfl)
        (by rw [h8 1 a x, hw1', Real.sqrt_one, one_smul]; try rfl)
    have hirr : S.reducedRealization.scaledSystem.IsIrreducible S.reducedTime v :=
      ((Fact.out : GeometricIrreducibleIff) X 𝒜 r s₁ V₁ S.reducedRep hPv₁ S.reducedBundle S.reducedPath S.reducedRealization.scaledSystem S.reducedRealization.isGeometric S.reducedTime v).2
        (irreducible_congr _ _ _ hA' hΦ' hs1.1)
    have hP := (((Fact.out : RealizationPerturbationAdmissible) X 𝒜 r s₁ V₁ S.reducedRep hPv₁ S.reducedBundle S.reducedPath S.reducedTimeSet S.reducedRealization S.pointwisePerturbation hS.pointwisePerturbation_isEquivariant.1).2
      S.reducedDomain hS.reducedDomain_isAdmissible.1).2.1 S.reducedTime v
    exact ⟨(hG.2 S.reducedTime v).2 ⟨hS.param_mem.2, hirr⟩, hP.2 (hS.reducedDomain_isAdmissible.2 v)⟩
  · rw [(hnz _).2, hnn, hn2, hD.cutoff_and_constants_eq.2.2]; exact flt.2.1

end ZeroSetReduction
end MonopoleEquations
