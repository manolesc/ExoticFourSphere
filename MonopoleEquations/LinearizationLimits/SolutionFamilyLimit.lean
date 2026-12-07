import MonopoleEquations.LinearizationLimits.LimitOfSolutionsSelfDualCurvature
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations

open LimitOfSolutions in
set_option maxHeartbeats 1600000 in
theorem existsSolutionFamilyLimit [Fact ExistsLimitOfBoundedThickenedFamily] [Fact WordValuesUniformlyBounded] [Fact WordValueTendstoModGauge] [Fact WordValuesAreSections] [Fact OperatorsTendstoModGauge]
    [Fact ConvergentSectionsCalculus] [Fact StandardRepresentationsCompatible] [Fact BlockWeightedExtensionIdentities] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] : ExistsSolutionFamilyLimit := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ _ P 𝒜 B hB 𝒟 hS p b hp hpx hbig ι l Bn z hz
  have hP : P.IsQuaternionicUnitary := hS.isAdmissible
  obtain ⟨κ, hbκ, hκ0, hJ⟩ := exists_nonneg_ge_boundedFamily_of_family hS hp hbig hz
  obtain ⟨B', t', c', S, g, m, hc0, hat, hlev⟩ :=
    (Fact.out : ExistsLimitOfBoundedThickenedFamily) r s V X P 𝒜 B hB 𝒟 hS p κ hp hpx ι l Bn z hJ
  have hc := tendstoModGaugeOffFinite_cut hc0
  have hsec : 𝒜.indicatorTarget c'.matterField ∈ B'.1.positiveActionCocycle.smoothSections := indicatorTarget_mem_smoothSections hc0.limit_isConfiguration
  obtain ⟨γ', -, hγ⟩ := (isCompact_closedBall (0 : StandardInnerSpace p.numWords) 1).ultrafilter_le_nhds
    (Ultrafilter.map (fun n => (z n).spinorParameter) l) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff]
      exact Filter.mem_map.2 (hz.mono fun n hn => mem_closedBall_zero_iff.2 hn.2.2.2.1))
  obtain ⟨γF', -, hγF⟩ := (isCompact_closedBall (0 : StandardInnerSpace p.numWords) 1).ultrafilter_le_nhds
    (Ultrafilter.map (fun n => (z n).curvatureParameter) l) (by
      rw [Ultrafilter.coe_map, Filter.le_principal_iff]
      exact Filter.mem_map.2 (hz.mono fun n hn => mem_closedBall_zero_iff.2 hn.2.2.2.2.1))
  rw [Ultrafilter.coe_map] at hγ hγF
  let z' : StabilizedConfiguration 𝒜 r s V p.numWords := ⟨t', ⟨c'.potential, 𝒜.indicatorTarget c'.matterField⟩, γ', γF'⟩
  have hc' : TendstoModGaugeOffFinite (l : Filter ι) 𝒟.metric Bn (fun n => (z n).time) (fun n => (z n).configuration) B' z'.time z'.configuration S g := hc
  have hz2 : ∀ᶠ n in (l : Filter ι), (z n).IsSolution ((Bn n).metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation ∧ (z n).time ∈ Icc (-1 : ℝ) 2 :=
    hz.mono fun n hn => ⟨hn.1, hn.2.1⟩
  have hev : ∀ᶠ n in (l : Filter ι), (z n).time ∈ Icc (-1 : ℝ) 2 ∧
      ((Bn n).metric 𝒟.metric (z n).time).IsSmoothConfiguration (z n).configuration := hz.mono fun n hn => ⟨hn.2.1, hn.1.isSmoothConfiguration⟩
  have hz'c : (B'.metric 𝒟.metric z'.time).IsSmoothConfigurationSection z'.configuration := ⟨hc.limit_isConfiguration, hsec⟩
  have hbd : ∀ᶠ n in (l : Filter ι), (z n).configuration.matterField ∈ (Bn n).1.positiveActionCocycle.smoothSections ∧ 𝒜.IsNormBoundedBy (z n).configuration.matterField b ∧
      𝒜.IsNormBoundedBy ((𝒟.metric (z n).time).localSelfDualCurvature (z n).configuration.potential) b := hz.mono fun n hn => ⟨hn.1.matterField_mem_smoothSections, hn.2.2.1, hn.2.2.2.2.2.2⟩
  have hvalw : ∀ w : OperatorWord 𝒜 r s V, w.IsAdmissible B → TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction
      (fun n => ((Bn n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration w) ((B'.metric 𝒟.metric z'.time).wordValue p.shift z'.configuration w) :=
    fun w hw => (Fact.out : WordValueTendstoModGauge) r s V X P 𝒜 B 𝒟.metric hP 𝒟.isSmoothFamily_metric ι l Bn _ _ B' z'.time z'.configuration S g hc' hev b p.shift
      hbig hbd hsec w hw
  have hval := fun i => hvalw _ (hp.2.1 i)
  have hnrm := tendsto_blockSqNorms hP 𝒟.isSmoothFamily_metric hc' hev hpx (hz.mono fun n hn => hn.2.2.1)
  have hsol : z'.IsSolution (B'.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation :=
    ⟨hc.limit_isConfiguration, hsec, selfDualCurvature_eq_perturbation_add_of_tendsto hP hpx hp hc' hz2 hz'c hval hnrm hγF, operatorAdjoint_comp_operator_eq_wordCombination_fst_of_tendsto hP hp hc' hz2 hz'c hval hγ,
      fun j => curvatureParameter_eq_constraint_of_tendsto hpx (hz2.mono fun n hn => hn.1) hnrm hγF j⟩
  have hJ' : ∀ᶠ n in (l : Filter ι), (z n).IsSolution ((Bn n).metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation ∧ (z n).time ∈ Icc (-1 : ℝ) 2 ∧
      𝒜.IsNormBoundedBy (z n).configuration.matterField κ ∧ ‖(z n).spinorParameter‖ ≤ 1 ∧
      ∀ i, 𝒜.IsNormBoundedBy (((Bn n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration (p.word i)) κ :=
    hJ.mono fun n hn => ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1,
      fun i => hn.2.2.2.2.2.2.2 i _ (mem_subwords_self _)⟩
  refine ⟨B', z', S, g, m, ⟨hc', ⟨hat.multiplicity_ne_zero, hat.tendsto_integral_factorNormSq⟩, hsol, ⟨hγ, hγF⟩,
    fun i w hw => hvalw w (isAdmissible_of_mem_subwords (hp.2.1 i) w hw), hnrm,
    tendsto_normSq hP hp hc' hJ' hsol hval hγ hγF⟩, hlev,
    isNormBoundedBy_matterField_of_tendsto hP 𝒟.isSmoothFamily_metric hc' hev (hz.mono fun n hn => hn.2.2.1),
    isNormBoundedBy_fieldStrength_of_tendsto hP 𝒟.isSmoothFamily_metric hc' hev (hz.mono fun n hn => hn.2.2.2.2.2.2)⟩

instance instFactLimitExists
    [Fact ExistsLimitOfBoundedThickenedFamily] [Fact WordValuesUniformlyBounded] [Fact WordValueTendstoModGauge] [Fact WordValuesAreSections] [Fact OperatorsTendstoModGauge]
    [Fact ConvergentSectionsCalculus] [Fact StandardRepresentationsCompatible] [Fact BlockWeightedExtensionIdentities] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothOperations] [Fact IntegralPropertiesHold] [Fact HasSmoothSectionCalculus]
    [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] : Fact ExistsSolutionFamilyLimit := ⟨existsSolutionFamilyLimit⟩

end MonopoleEquations
