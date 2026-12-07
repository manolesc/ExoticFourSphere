import MonopoleEquations.LinearizationLimits.SelfDualCurvatureOfSolutions
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
open WeightedDensityMaxBound

theorem stabilizedSolution_weightedNorm_le [Fact BlockWeightedExtensionIdentities] [Fact UniformMeanValueBound] [Fact CurvatureVolumeBounded] [Fact SpinorSecondOrderCurvatureIdentities] [Fact LocalMaxAndSecondDerivInCoordinates]
    [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact HasAssociatedBundleCocycles] [Fact BilinearProductRule] : ThickenedSolutionAPrioriBound := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hSet E hE
  have hP : P.IsQuaternionicUnitary := hSet.isAdmissible
  obtain ⟨-, hnorm, -, -, hwt, ⟨Cμ, hCμ⟩, -, -⟩ := (Fact.out : BlockWeightedExtensionIdentities) r s V P 1 hP E hE
  obtain ⟨cp, hcp, hprop⟩ := hE.exists_inner_sq_le_norm_momentMap_sq
  have hCμ' : ∀ n v, ‖P.scaledMomentMap 1 (E.weightOperator n v) v‖ ≤ max Cμ 0 * ⟪E.weightOperator n v, v⟫ := fun n v =>
    (hCμ n v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (inner_weightOperator_self_nonneg hP hE n v))
  obtain ⟨m, hm, T, hT0, hmT⟩ := exists_coupling_pos_le_and_abs_le 𝒟 hSet.coupling_pos
  obtain ⟨H, hH, hη⟩ := exists_norm_perturbation_le hP 𝒟
  obtain ⟨Cg, hCg, hgeom⟩ := (Fact.out : CurvatureVolumeBounded) r s V X P 𝒜 B 𝒟.metric hP 𝒟.isSmoothFamily_metric
  set C0 := max 1 ((Cg / 4 + (H + 1) * max Cμ 0 + 2) / (m * cp)) with hC0
  set C1 := H + 1 + T * (max Cμ 0 * C0) with hC1
  obtain ⟨Cn, hCn⟩ := hE.bounded_of_weightedSum_le (C0 * Cg)
  obtain ⟨K, hK0, hK⟩ := exists_norm_scaledMomentMap_one_le (P := P)
  set Cmv := max ((E.numBlocks : ℝ) * Cn) (Cg / 4 + C1 * K + 1) with hCmv
  obtain ⟨Cmv', hmv⟩ := (Fact.out : UniformMeanValueBound) r s V X P 𝒜 B 𝒟.metric hP 𝒟.isSmoothFamily_metric Cmv
  refine ⟨max (max Cmv' C1) 0 + 1, by linarith [le_max_right (max Cmv' C1) 0], fun b' => ?_⟩
  obtain ⟨A, hA0, hAbd⟩ : ∃ A, 0 ≤ A ∧ ∀ n : Fin E.numBlocks → ℝ, (∀ β, n β ∈ Icc 0 (b' ^ 2 * Cg)) →
      ∑ β, E.blockWeight n β ≤ A := by
    have hc : Continuous fun n : Fin E.numBlocks → ℝ => ∑ β, E.blockWeight n β :=
      continuous_finset_sum _ fun β _ => (continuous_apply β).comp hE.contDiff_weight_constraint.1.continuous
    obtain ⟨A, hA⟩ := (isCompact_univ_pi fun _ : Fin E.numBlocks =>
      isCompact_Icc (a := (0 : ℝ)) (b := b' ^ 2 * Cg)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max A 0, le_max_right _ _, fun n hn => ?_⟩
    have := hA n (Set.mem_univ_pi.2 hn)
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans (this.trans (le_max_left _ _))
  refine ⟨1 / (1 + A), by positivity, fun p hpx B' z hz ht hΦb hγF hUγ hUγF => ?_⟩
  subst hpx
  have hg := hgeom z.time ht
  have hsc : ∀ a, ∀ x ∈ 𝒜.chartTarget a, |((𝒟.metric z.time).frame a).scalarCurvature x| ≤ Cg := fun a x hx => (hg.2.2.1 a x hx).1
  have hMe : (B'.metric 𝒟.metric z.time).frameGeometry.IntegralProperties := (@Fact.out IntegralPropertiesHold _) (B'.metric 𝒟.metric z.time).frameGeometry
  have capi : TransitionCocycle.SmoothSectionCalculus (B'.metric 𝒟.metric z.time).frameGeometry B'.1.positiveActionCocycle B'.1.positiveActionCocycle :=
    (@Fact.out HasSmoothSectionCalculus _) (B'.metric 𝒟.metric z.time).frameGeometry _ _
  have hBA : B'.1.HasOrthogonalAssociatedCocycles B'.1.adjointCocycle := (@Fact.out HasAssociatedBundleCocycles _) B'.1.adjointCocycle hP
  have hvalid := hBA.positiveActionCocycle_isOrthogonalCocycle
  have hΦsec : B'.1.positiveActionCocycle.IsSmoothSection z.configuration.matterField := hz.isSmoothConfiguration.isSmoothSection
  have hπc : ∀ β, 𝒜.IsContinuous (fun a x => ‖p.extension.blockProjection β (z.configuration.matterField a x)‖ ^ 2) := fun β =>
    (capi.isSmooth_norm_sq hvalid (capi.isSmoothSection_map (isConstantBundleMap_blockProjection hE β) hΦsec)).2.1
  have hπle : ∀ β v, ‖p.extension.blockProjection β v‖ ^ 2 ≤ ‖v‖ ^ 2 := fun β v => by
    rw [hnorm v]
    exact Finset.single_le_sum (f := fun β => ‖p.extension.blockProjection β v‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ β)
  have hint : ∀ f, (B'.metric 𝒟.metric z.time).frameGeometry.integral f = (𝒟.metric z.time).frameGeometry.integral f := integral_ofSameSpinTransitions (𝒟.metric z.time) B'.2.1
  have hvol : (B'.metric 𝒟.metric z.time).frameGeometry.integral (fun _ _ => 1) ≤ Cg := (hint _).trans_le hg.2.1
  have hn0 : ∀ β, 0 ≤ p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration β := fun β => hMe.integral_nonneg fun a x _ => sq_nonneg _
  have hnb : ∀ β, p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration β ≤ b' ^ 2 * Cg := fun β => by
    have h1 : p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration β ≤ (B'.metric 𝒟.metric z.time).frameGeometry.integral (fun _ _ => b' ^ 2) :=
      hMe.integral_mono (hπc β) (isContinuous_const _) fun a x hx =>
        (hπle β _).trans (pow_le_pow_left₀ (norm_nonneg _) (hΦb a x hx) 2)
    have h2 := hMe.integral_const_mul (b' ^ 2) (fun _ _ => 1)
    simp only [mul_one] at h2
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hvol (sq_nonneg _))
  have hwA : ∀ v, ‖p.extension.weightOperator (p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration) v‖ ^ 2 ≤
      A * ⟪p.extension.weightOperator (p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration) v, v⟫ := fun v =>
    (hwt _ v).2.trans (mul_le_mul_of_nonneg_right (hAbd _ fun β => ⟨hn0 β, hnb β⟩) (inner_weightOperator_self_nonneg hP hE _ v))
  have hf := inner_weightOperator_matterField_le_of_isSolution hP 𝒟 p hE B' z hz hUγ hUγF hA0 hwA hm (fun f => (hmT z.time ht f).1) hcp hprop
    (le_max_right _ _) hCμ' hCg.le hsc hH (hη z.time ht) le_rfl
  have hF := localSelfDualCurvature_isNormBoundedBy_of_isSolution hP 𝒟 p hE B' z hz hUγF hA0 (fun f => (hmT z.time ht f).2) hT0 (le_max_right _ _)
    hCμ' (hη z.time ht) hf
  have hsplit : ∀ c : Fin p.extension.numBlocks → ℝ, (B'.metric 𝒟.metric z.time).frameGeometry.integral
      (fun a x => ∑ β, c β * ‖p.extension.blockProjection β (z.configuration.matterField a x)‖ ^ 2) = ∑ β, c β * p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration β :=
    fun c => by
      rw [hMe.integral_finset_sum Finset.univ (fun β _ => isContinuous_const_mul (c β) (hπc β))]
      exact Finset.sum_congr rfl fun β _ => hMe.integral_const_mul (c β) _
  have hC0pos : 0 ≤ C0 := le_trans zero_le_one (le_max_left _ _)
  have hsum : ∑ β, p.extension.blockWeight (p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration) β * p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration β ≤ C0 * Cg := by
    rw [← hsplit]
    have hfeq : (fun a x => ∑ β, p.extension.blockWeight (p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration) β * ‖p.extension.blockProjection β (z.configuration.matterField a x)‖ ^ 2) =
        fun a x => ⟪p.extension.weightOperator (p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration) (z.configuration.matterField a x), z.configuration.matterField a x⟫ := by
      funext a x; exact ((hwt _ _).1).symm
    rw [hfeq]
    have hwΦ := capi.isSmoothSection_map (isConstantBundleMap_weightOperator hE (p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration)) hΦsec
    have hfc := (capi.isSmooth_inner hvalid hwΦ hΦsec).1
    have h1 := hMe.integral_mono hfc (isContinuous_const C0) hf
    have h2 := hMe.integral_const_mul C0 (fun _ _ => 1)
    simp only [mul_one] at h2
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hvol hC0pos)
  have hκ : ∀ j, |p.extension.constraint (p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration) j| ≤ 1 / 2 := fun j => by
    rw [← hz.curvatureParameter_eq_constraint j, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le z.curvatureParameter (p.constraintIndex j)).trans hγF
  have hnC := hCn _ hn0 hκ hsum
  have hn2 : (𝒟.metric z.time).l2NormSq z.configuration.matterField ≤ Cmv := by
    have e1 : (𝒟.metric z.time).l2NormSq z.configuration.matterField = (B'.metric 𝒟.metric z.time).frameGeometry.integral
        (fun a x => ∑ β, (1 : ℝ) * ‖p.extension.blockProjection β (z.configuration.matterField a x)‖ ^ 2) := by
      rw [hint]; unfold CompatibleMetric.l2NormSq; congr 1; funext a x; rw [hnorm]; simp
    rw [e1, hsplit]
    calc ∑ β, 1 * p.extension.blockSqNorms (B'.metric 𝒟.metric z.time) z.configuration β ≤ ∑ _β : Fin p.extension.numBlocks, Cn :=
          Finset.sum_le_sum fun β _ => by rw [one_mul]; exact hnC β
      _ = p.extension.numBlocks * Cn := by simp
      _ ≤ Cmv := le_max_left _ _
  have hconn : B'.1.positiveActionCocycle.IsMetricConnection (𝒟.metric z.time).frameGeometry (fun a => P.positiveSpinorConnection ((𝒟.metric z.time).frame a) (z.configuration.potential a)) :=
    isMetricConnection_of_ofSameSpinTransitions B'.2.1 (𝒟.metric z.time) (((@Fact.out HasSmoothOperations _) (B'.metric 𝒟.metric z.time) (𝒟.coupling z.time) hP).positiveSpinorConnection_isMetricConnection hz.isSmoothConfiguration.isConnection)
  have hlow := neg_mul_le_inner_divCovariantDeriv_of_isSolution (Cmv := Cmv) hP 𝒟 p hE B' z hz hUγ hA0 hsc hF hK0 hK (le_max_right _ _)
  have hΦbd := hmv z.time ht V B'.1.positiveActionCocycle _ hvalid hconn z.configuration.matterField hΦsec hn2 hlow
  have e1 := le_max_left (max Cmv' C1) 0
  have e2 := le_max_left Cmv' C1
  have e3 := le_max_right Cmv' C1
  exact ⟨fun a x hx => lt_of_le_of_lt (hΦbd a x hx) (by linarith),
    fun a x hx => (hF a x hx).trans (by linarith)⟩

instance instFactMaximumPrincipleThickening
    [Fact BlockWeightedExtensionIdentities] [Fact UniformMeanValueBound] [Fact CurvatureVolumeBounded] [Fact SpinorSecondOrderCurvatureIdentities] [Fact LocalMaxAndSecondDerivInCoordinates]
    [Fact AtlasPropertiesHold] [Fact HasSmoothSectionCalculus] [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact HasAssociatedBundleCocycles] [Fact BilinearProductRule] :
    Fact ThickenedSolutionAPrioriBound := ⟨stabilizedSolution_weightedNorm_le⟩

end MonopoleEquations
