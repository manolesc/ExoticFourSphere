import MonopoleEquations.NeckSplicingLimits.CovariantSectionLimit
open scoped ContDiff Topology RealInnerProductSpace Manifold
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

open CovariantSectionLimits in
theorem sectionInnerCokernelConverges [Fact IntegralLimitWithAtoms] [Fact OperatorsTendstoModGauge] [Fact StandardRepresentationsCompatible] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] [Fact AtlasPropertiesHold]
    [Fact IntegralPropertiesHold] [Fact TendstoSmoothLocallyProperties] [Fact TendstoSmoothLocallyClosureProperties] : SectionInnerCokernelConverges := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p ι l k z T S g m zv lam gv κ hH ξ ξ' ψ hP
  have hv : P.IsQuaternionicUnitary := hS.isAdmissible
  have hL := hH.isSolutionFamilyLimit
  have hnsq : Tendsto (fun n => (𝒟.metric (z n).time).frameGeometry.integral fun a x =>
      ⟪𝒜.indicatorTarget (covariantOperatorSection (𝒟.metric (z n).time) (z n).configuration) a x, 𝒜.indicatorTarget (covariantOperatorSection (𝒟.metric (z n).time) (z n).configuration) a x⟫) l
      (𝓝 ((𝒟.metric T.configuration.time).frameGeometry.integral fun a x =>
        ⟪𝒜.indicatorTarget (covariantOperatorSection (𝒟.metric T.configuration.time) T.configuration.configuration) a x, 𝒜.indicatorTarget (covariantOperatorSection (𝒟.metric T.configuration.time) T.configuration.configuration) a x⟫)) := by
    have h := (hL.tendsto_normSq.sub (hL.tendsto_parameters.1.inner hL.tendsto_parameters.1)).sub (hL.tendsto_parameters.2.inner hL.tendsto_parameters.2)
    have e1 : ∀ n, (z n).normSq (LiftedPrincipalBundle.EquivalentOffFinite.metric (⟨B, hB⟩ : B.EquivalentOffFinite) 𝒟.metric) - ⟪(z n).spinorParameter, (z n).spinorParameter⟫ - ⟪(z n).curvatureParameter, (z n).curvatureParameter⟫ =
        (𝒟.metric (z n).time).frameGeometry.integral fun a x =>
          ⟪𝒜.indicatorTarget (covariantOperatorSection (𝒟.metric (z n).time) (z n).configuration) a x, 𝒜.indicatorTarget (covariantOperatorSection (𝒟.metric (z n).time) (z n).configuration) a x⟫ := fun n => by
      have e : (z n).normSq (LiftedPrincipalBundle.EquivalentOffFinite.metric (⟨B, hB⟩ : B.EquivalentOffFinite) 𝒟.metric) = ((LiftedPrincipalBundle.EquivalentOffFinite.metric (⟨B, hB⟩ : B.EquivalentOffFinite) 𝒟.metric (z n).time).frameGeometry.integral fun a x =>
          ⟪𝒜.indicatorTarget (covariantOperatorSection (LiftedPrincipalBundle.EquivalentOffFinite.metric (⟨B, hB⟩ : B.EquivalentOffFinite) 𝒟.metric (z n).time) (z n).configuration) a x,
            𝒜.indicatorTarget (covariantOperatorSection (LiftedPrincipalBundle.EquivalentOffFinite.metric (⟨B, hB⟩ : B.EquivalentOffFinite) 𝒟.metric (z n).time) (z n).configuration) a x⟫) +
          ⟪(z n).spinorParameter, (z n).spinorParameter⟫ + ⟪(z n).curvatureParameter, (z n).curvatureParameter⟫ := rfl
      rw [e, integral_frameGeometry_metric, covariantOperatorSection_metric]; ring
    have e2 : T.configuration.normSq (T.bundle.metric 𝒟.metric) - ⟪T.configuration.spinorParameter, T.configuration.spinorParameter⟫ - ⟪T.configuration.curvatureParameter, T.configuration.curvatureParameter⟫ =
        (𝒟.metric T.configuration.time).frameGeometry.integral fun a x =>
          ⟪𝒜.indicatorTarget (covariantOperatorSection (𝒟.metric T.configuration.time) T.configuration.configuration) a x, 𝒜.indicatorTarget (covariantOperatorSection (𝒟.metric T.configuration.time) T.configuration.configuration) a x⟫ := by
      have e : T.configuration.normSq (T.bundle.metric 𝒟.metric) = ((T.bundle.metric 𝒟.metric T.configuration.time).frameGeometry.integral fun a x =>
          ⟪𝒜.indicatorTarget (covariantOperatorSection (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration) a x, 𝒜.indicatorTarget (covariantOperatorSection (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration) a x⟫) +
          ⟪T.configuration.spinorParameter, T.configuration.spinorParameter⟫ + ⟪T.configuration.curvatureParameter, T.configuration.curvatureParameter⟫ := rfl
      rw [e, integral_frameGeometry_metric, covariantOperatorSection_metric]; ring
    rw [← e2]
    exact h.congr e1
  have hw : ∀ᶠ n in (l : Filter ι), B.negativeActionCocycle.IsSmoothSection (ξ n).1 ∧
      (𝒟.metric (z n).time).frameGeometry.integral (fun a x => ⟪(ξ n).1 a x, (ξ n).1 a x⟫) ≤ 1 := by
    filter_upwards [hP.isBoundedChiralAdjointFamily] with n h
    refine ⟨h.1.1.1, ?_⟩
    have e : ThickeningChoice.spinorParameterInner (𝒟.metric (z n).time) (ξ n) (ξ n) = (𝒟.metric (z n).time).frameGeometry.integral
        (fun a x => ⟪(ξ n).1 a x, (ξ n).1 a x⟫) + ⟪(ξ n).2.1, (ξ n).2.1⟫ + ⟪(ξ n).2.2, (ξ n).2.2⟫ := rfl
    have h1 := h.2
    rw [e] at h1
    linarith [real_inner_self_nonneg (x := (ξ n).2.1), real_inner_self_nonneg (x := (ξ n).2.2)]
  have hI := tendsto_integral_inner_covariantOperatorSection hB 𝒟.metric hv 𝒟.isSmoothFamily_metric hL.tendstoModGauge hH.bubbleTreeConvergence.eventually_time_mem_and_isSmoothConfiguration hw hP.mem_chiralAdjointSolutionSet.1.1.1 hP.tendsto_base.1 hnsq
  have h21 : Tendsto (fun n => (ξ n).2.1) l (𝓝 ξ'.2.1) := (continuous_fst.tendsto _).comp hP.tendsto_base.2
  have h22 : Tendsto (fun n => (ξ n).2.2) l (𝓝 ξ'.2.2) := (continuous_snd.tendsto _).comp hP.tendsto_base.2
  have e3 : ThickeningChoice.spinorParameterInner (T.bundle.metric 𝒟.metric T.configuration.time) (T.configuration.stabilizedSection (T.bundle.metric 𝒟.metric)) ξ' =
      ((T.bundle.metric 𝒟.metric T.configuration.time).frameGeometry.integral fun a x => ⟪𝒜.indicatorTarget (covariantOperatorSection (T.bundle.metric 𝒟.metric T.configuration.time) T.configuration.configuration) a x, ξ'.1 a x⟫) +
        ⟪T.configuration.spinorParameter, ξ'.2.1⟫ + ⟪T.configuration.curvatureParameter, ξ'.2.2⟫ := rfl
  rw [e3, integral_frameGeometry_metric, covariantOperatorSection_metric]
  exact (hI.add (hL.tendsto_parameters.1.inner h21)).add (hL.tendsto_parameters.2.inner h22)

instance instFactSectionLimitWithAtoms
    [Fact IntegralLimitWithAtoms] [Fact OperatorsTendstoModGauge] [Fact StandardRepresentationsCompatible] [Fact HasSmoothOperations] [Fact HasSmoothSectionCalculus] [Fact AtlasPropertiesHold]
    [Fact IntegralPropertiesHold] [Fact TendstoSmoothLocallyProperties] [Fact TendstoSmoothLocallyClosureProperties] : Fact SectionInnerCokernelConverges := ⟨sectionInnerCokernelConverges⟩

end MonopoleEquations
