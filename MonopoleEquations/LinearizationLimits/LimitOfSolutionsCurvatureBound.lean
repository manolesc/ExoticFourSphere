import MonopoleEquations.LinearizationLimits.LimitOfSolutionsNormIdentity
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LimitOfSolutions
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

section
variable [Fact ConvergentSectionsCalculus] [Fact StandardRepresentationsCompatible] [Fact HasSmoothSectionCalculus] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]
  (hP : P.IsQuaternionicUnitary) {M : ℝ → CompatibleMetric B} (hM : CompatibleMetric.IsSmoothFamily M) {ι : Type} {l : Ultrafilter ι}
  {Bn : ι → B.EquivalentOffFinite} {tn : ι → ℝ} {cn : ι → Configuration 𝒜 r s V} {B' : B.EquivalentOffFinite} {t' : ℝ} {c' : Configuration 𝒜 r s V}
  {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}
  (hc : TendstoModGaugeOffFinite (l : Filter ι) M Bn tn cn B' t' c' S g)
  (hev : ∀ᶠ n in (l : Filter ι), tn n ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric M (tn n)).IsSmoothConfiguration (cn n))
include hP hM hc hev

theorem isNormBoundedBy_fieldStrength_of_tendsto [Fact OperatorsTendstoModGauge] [Fact HasSmoothOperations] {b : ℝ} (hb : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy ((M (tn n)).localSelfDualCurvature (cn n).potential) b) :
    𝒜.IsNormBoundedBy ((M t').localSelfDualCurvature c'.potential) b := by
  have hSP : ConvergentSectionsCalculus := Fact.out
  have hOC : OperatorsTendstoModGauge := Fact.out
  have hT0 := (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B (M 0) hP
  have hrep : IsQuotientOrthogonalRep P (selfDualTensorAction (r := r) (s := s)) := hT0.1.2.1
  have hκ : ∀ (B0 : LiftedPrincipalBundle P 𝒜) (M0 : CompatibleMetric B0), B0.associatedCocycle (selfDualTensorAction (r := r) (s := s)) = B0.selfDualCocycle B0.adjointCocycle :=
    fun B0 M0 => ((Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B0 M0 hP).2.1.2.1
  have hu : ∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle selfDualTensorAction).IsSmoothSection ((M (tn n)).localSelfDualCurvature (cn n).potential) :=
    hev.mono fun n hn => by
      rw [hκ _ ((Bn n).metric M 0)]; exact (hasSmoothOperations_of_fact ((Bn n).metric M (tn n)) 1 hP).isSmoothSection_selfDualFieldStrength hn.2.isConnection
  have hu' : (B'.1.associatedCocycle selfDualTensorAction).IsSmoothSection ((M t').localSelfDualCurvature c'.potential) := by
    rw [hκ _ (B'.metric M t')]; exact (hasSmoothOperations_of_fact (B'.metric M t') 1 hP).isSmoothSection_selfDualFieldStrength hc.limit_isConfiguration.isConnection
  exact (hSP r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hc hev _ selfDualTensorAction hrep _ _ hu hu'
    (hOC r s V X P 𝒜 B M hP hM ι l Bn tn cn B' t' c' S g hc hev).1).1 b hb

end

theorem innerSections_metric_eq {B0 : LiftedPrincipalBundle P 𝒜} (B1 : B0.EquivalentOffFinite) (M : ℝ → CompatibleMetric B0) (t : ℝ) {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] (u v : 𝒜.LocalFamily W) :
    (B1.metric M t).l2Inner u v = (M t).l2Inner u v := integral_frameGeometry_metric_eq B1 M t _

theorem isSmoothSection_wordCombination_fst [Fact WordValuesAreSections] [Fact DeformationOperatorGlobalProperties] (hP : P.IsQuaternionicUnitary) {p : ThickeningChoice 𝒜 r s V} {B0 : LiftedPrincipalBundle P 𝒜}
    (M0 : CompatibleMetric B0) {c : Configuration 𝒜 r s V} (hc : M0.IsSmoothConfigurationSection c) (hp : p.IsAdmissible B0) (γ : StandardInnerSpace p.numWords) :
    B0.positiveActionCocycle.IsSmoothSection (fun a x => (p.wordCombination M0 c γ a x).fst) := by
  have hU := ((Fact.out : WordValuesAreSections) r s V X P 𝒜 B0 M0 hP p.shift c hp.1 hc).2 p rfl hp γ
  exact ((((Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B0 M0 hP).2.2.2.2.1 _).1 hU.1).1

theorem tendsto_normSq [Fact ConvergentSectionsCalculus] [Fact StandardRepresentationsCompatible] [Fact HasSmoothSectionCalculus] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp]
    [Fact DeformationOperatorGlobalProperties] [Fact IntegralPropertiesHold] [Fact HasSmoothOperations] [Fact WordValuesAreSections] {𝒟 : DeformationPath B} (hP : P.IsQuaternionicUnitary)
    {p : ThickeningChoice 𝒜 r s V} (hp : p.IsAdmissible B) {ι : Type} {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite}
    {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {B' : B.EquivalentOffFinite} {z' : StabilizedConfiguration 𝒜 r s V p.numWords} {S : Finset X}
    {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {κ : ℝ}
    (hc : TendstoModGaugeOffFinite (l : Filter ι) 𝒟.metric Bn (fun n => (z n).time) (fun n => (z n).configuration) B' z'.time z'.configuration S g)
    (hz : ∀ᶠ n in (l : Filter ι), (z n).IsSolution ((Bn n).metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation ∧ (z n).time ∈ Icc (-1 : ℝ) 2 ∧
      𝒜.IsNormBoundedBy (z n).configuration.matterField κ ∧ ‖(z n).spinorParameter‖ ≤ 1 ∧
      ∀ i, 𝒜.IsNormBoundedBy (((Bn n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration (p.word i)) κ)
    (hz' : z'.IsSolution (B'.metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation)
    (hval : ∀ i, TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction
      (fun n => ((Bn n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration (p.word i)) ((B'.metric 𝒟.metric z'.time).wordValue p.shift z'.configuration (p.word i)))
    (hγ : Tendsto (fun n => (z n).spinorParameter) l (𝓝 z'.spinorParameter)) (hγF : Tendsto (fun n => (z n).curvatureParameter) l (𝓝 z'.curvatureParameter)) :
    Tendsto (fun n => (z n).normSq ((Bn n).metric 𝒟.metric)) l (𝓝 (z'.normSq (B'.metric 𝒟.metric))) := by
  have hev : ∀ᶠ n in (l : Filter ι), (z n).time ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric 𝒟.metric (z n).time).IsSmoothConfiguration (z n).configuration :=
    hz.mono fun n hn => ⟨hn.2.1, hn.1.isSmoothConfiguration⟩
  have hSP : ConvergentSectionsCalculus := Fact.out
  have hT0 := (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B (𝒟.metric 0) hP
  have hrep : IsQuotientOrthogonalRep P P.positiveAction := hT0.1.2.2.2.1
  have hgA : gaugeAction P.positiveAction = fun g v => P.groupAction g v := hT0.2.2.1.2.2.1
  have hκ := actionCocycle_positiveAction_eq hP 𝒟.isSmoothFamily_metric hc hev
  have hu : ∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle P.positiveAction).IsSmoothSection (z n).configuration.matterField := hev.mono fun n hn => by
    rw [hκ _ ((Bn n).metric 𝒟.metric 0)]; exact hn.2.isSmoothSection
  have hu' : (B'.1.associatedCocycle P.positiveAction).IsSmoothSection z'.configuration.matterField := by
    rw [hκ _ (B'.metric 𝒟.metric 0)]; exact hc.limit_isConfiguration.isSmoothSection
  have hcu : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.positiveAction) (fun n => (z n).configuration.matterField) z'.configuration.matterField := by
    rw [hgA]; exact hc.tendsto_matterField
  have hv : ∀ᶠ n in (l : Filter ι), ((Bn n).1.associatedCocycle P.positiveAction).IsSmoothSection
      (fun a x => (p.wordCombination ((Bn n).metric 𝒟.metric (z n).time) (z n).configuration (z n).spinorParameter a x).fst) := hz.mono fun n hn => by
    rw [hκ _ ((Bn n).metric 𝒟.metric 0)]
    exact isSmoothSection_wordCombination_fst hP _ ⟨hn.1.isSmoothConfiguration, hn.1.matterField_mem_smoothSections⟩ (thickening_isAdmissible_of_hasSameSpinTransitions (Bn n).2.1 hp) _
  have hv' : (B'.1.associatedCocycle P.positiveAction).IsSmoothSection (fun a x => (p.wordCombination (B'.metric 𝒟.metric z'.time) z'.configuration z'.spinorParameter a x).fst) := by
    rw [hκ _ (B'.metric 𝒟.metric 0)]
    exact isSmoothSection_wordCombination_fst hP _ ⟨hz'.isSmoothConfiguration, hz'.matterField_mem_smoothSections⟩ (thickening_isAdmissible_of_hasSameSpinTransitions B'.2.1 hp) _
  have hcv : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.positiveAction)
      (fun n a x => (p.wordCombination ((Bn n).metric 𝒟.metric (z n).time) (z n).configuration (z n).spinorParameter a x).fst)
      (fun a x => (p.wordCombination (B'.metric 𝒟.metric z'.time) z'.configuration z'.spinorParameter a x).fst) := by
    rw [hgA]; exact tendstoSectionsModGauge_wordCombination_fst p hval hγ fun a => (hc.tendsto_matterField a).isOpen
  have hbd : ∀ᶠ n in (l : Filter ι), 𝒜.IsNormBoundedBy (z n).configuration.matterField (max κ (p.numWords * κ)) ∧
      𝒜.IsNormBoundedBy (fun a x => (p.wordCombination ((Bn n).metric 𝒟.metric (z n).time) (z n).configuration (z n).spinorParameter a x).fst) (max κ (p.numWords * κ)) :=
    hz.mono fun n hn => ⟨isNormBoundedBy_mono hn.2.2.1 (le_max_left _ _),
      isNormBoundedBy_mono (isNormBoundedBy_wordCombination_fst p _ _ hn.2.2.2.1 hn.2.2.2.2) (le_max_right _ _)⟩
  have hip := (((hSP r s V X P 𝒜 B 𝒟.metric hP 𝒟.isSmoothFamily_metric ι l Bn _ _ B' z'.time z'.configuration S g hc hev V P.positiveAction hrep _ _
    hu hu' hcu).2.2.2 _ _ hv hv' hcv).2.2 _ hbd).1
  have e : ∀ᶠ n in (l : Filter ι), (𝒟.metric (z n).time).l2Inner (z n).configuration.matterField
      (fun a x => (p.wordCombination ((Bn n).metric 𝒟.metric (z n).time) (z n).configuration (z n).spinorParameter a x).fst) + ‖(z n).spinorParameter‖ ^ 2 +
      ‖(z n).curvatureParameter‖ ^ 2 = (z n).normSq ((Bn n).metric 𝒟.metric) := hz.mono fun n hn => by
    rw [normSq_eq_inner_wordCombination_of_isSolution hP _ _ _ (z n) hn.1, innerSections_metric_eq]
  refine Tendsto.congr' e ?_
  rw [normSq_eq_inner_wordCombination_of_isSolution hP _ _ _ z' hz', innerSections_metric_eq]
  exact (hip.add (((continuous_norm.tendsto _).comp hγ).pow 2)).add
    (((continuous_norm.tendsto _).comp hγF).pow 2)

end LimitOfSolutions
end MonopoleEquations
