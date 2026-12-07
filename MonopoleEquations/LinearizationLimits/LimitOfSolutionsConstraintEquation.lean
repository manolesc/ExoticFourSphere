import MonopoleEquations.LinearizationLimits.LimitOfSolutionsCurvatureBound
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LimitOfSolutions
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem positiveActionCocycle_hom_weight (E : BlockWeightedExtension V) (hE : E.IsAdmissible P) (B0 : LiftedPrincipalBundle P 𝒜) (n : Fin E.numBlocks → ℝ) : B0.positiveActionCocycle.IsConstantBundleMap B0.positiveActionCocycle (E.weightOperator n) := by
  intro a b x hx
  ext v
  simp only [ContinuousLinearMap.comp_apply, BlockWeightedExtension.weightOperator, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun β _ => ?_
  congr 1
  rw [← ContinuousLinearMap.comp_apply, positiveActionCocycle_hom_of_isEquivariantProjection (hE.blocks.isEquivariantProjection β) B0 a b x hx,
    ContinuousLinearMap.comp_apply]

theorem isSmoothSection_wordCombination [Fact WordValuesAreSections] (hP : P.IsQuaternionicUnitary) {p : ThickeningChoice 𝒜 r s V} {B0 : LiftedPrincipalBundle P 𝒜}
    (M0 : CompatibleMetric B0) {c : Configuration 𝒜 r s V} (hc : M0.IsSmoothConfigurationSection c) (hp : p.IsAdmissible B0) (γ : StandardInnerSpace p.numWords) :
    B0.positiveFieldCocycle.IsSmoothSection (p.wordCombination M0 c γ) :=
  (((Fact.out : WordValuesAreSections) r s V X P 𝒜 B0 M0 hP p.shift c hp.1 hc).2 p rfl hp γ).1

theorem tendstoSectionsModGauge_comp_equivariantProjection [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] {π : V →L[ℝ] V} (hb : P.IsEquivariantProjection π)
    {ι : Type} {l : Ultrafilter ι} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} {Φ : ι → 𝒜.LocalFamily V}
    {Φ' : 𝒜.LocalFamily V} (h : TendstoSectionsModGauge (l : Filter ι) S g (fun g v => P.groupAction g v) Φ Φ') :
    TendstoSectionsModGauge (l : Filter ι) S g (fun g v => P.groupAction g v) (fun n a x => π (Φ n a x)) (fun a x => π (Φ' a x)) := by
  intro a
  refine (TendstoSmoothLocally.continuousLinearMap π (h a)).congr_of_forall_eq (fun n x => ?_) (fun x => rfl)
  have := congrArg (fun L : V →L[ℝ] V => L (Φ n a x)) (hb.2.2.2 (g n a x))
  simpa only [ContinuousLinearMap.mul_apply] using this

section
variable {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ι : Type} {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite}
  {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {B' : B.EquivalentOffFinite} {z' : StabilizedConfiguration 𝒜 r s V p.numWords} {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)}

theorem curvatureParameter_eq_constraint_of_tendsto (hpx : p.extension.IsAdmissible P)
    (hz : ∀ᶠ n in (l : Filter ι), (z n).IsSolution ((Bn n).metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation)
    (hnrm : Tendsto (fun n => p.extension.blockSqNorms ((Bn n).metric 𝒟.metric (z n).time) (z n).configuration) l
      (𝓝 (p.extension.blockSqNorms (B'.metric 𝒟.metric z'.time) z'.configuration)))
    (hγF : Tendsto (fun n => (z n).curvatureParameter) l (𝓝 z'.curvatureParameter)) (j : Fin p.extension.numConstraints) :
    z'.curvatureParameter (p.constraintIndex j) = p.extension.constraint (p.extension.blockSqNorms (B'.metric 𝒟.metric z'.time) z'.configuration) j :=
  tendsto_nhds_unique (tendsto_apply_of_tendsto hγF (p.constraintIndex j))
    (((((continuous_apply j).comp hpx.contDiff_weight_constraint.2.continuous).tendsto _).comp hnrm).congr'
      (hz.mono fun n hn => (hn.curvatureParameter_eq_constraint j).symm))

theorem operatorAdjoint_comp_operator_eq_wordCombination_fst_of_tendsto [Fact OperatorsTendstoModGauge] [Fact StandardRepresentationsCompatible] [Fact HasSmoothOperations] [Fact WordValuesAreSections] [Fact DeformationOperatorGlobalProperties] [Fact HasSmoothSectionCalculus]
    [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] (hP : P.IsQuaternionicUnitary) (hp : p.IsAdmissible B)
    (hc : TendstoModGaugeOffFinite (l : Filter ι) 𝒟.metric Bn (fun n => (z n).time) (fun n => (z n).configuration) B' z'.time z'.configuration S g)
    (hz : ∀ᶠ n in (l : Filter ι), (z n).IsSolution ((Bn n).metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation ∧ (z n).time ∈ Icc (-1 : ℝ) 2)
    (hz'c : (B'.metric 𝒟.metric z'.time).IsSmoothConfigurationSection z'.configuration)
    (hval : ∀ i, TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction
      (fun n => ((Bn n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration (p.word i)) ((B'.metric 𝒟.metric z'.time).wordValue p.shift z'.configuration (p.word i)))
    (hγ : Tendsto (fun n => (z n).spinorParameter) l (𝓝 z'.spinorParameter)) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, P.chiralOperatorAdjoint ((B'.metric 𝒟.metric z'.time).frame a) (z'.configuration.potential a)
      (P.chiralOperator ((B'.metric 𝒟.metric z'.time).frame a) (z'.configuration.potential a) (z'.configuration.matterField a)) x = (p.wordCombination (B'.metric 𝒟.metric z'.time) z'.configuration z'.spinorParameter a x).fst := by
  have hev : ∀ᶠ n in (l : Filter ι), (z n).time ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric 𝒟.metric (z n).time).IsSmoothConfiguration (z n).configuration :=
    hz.mono fun n hn => ⟨hn.2, hn.1.isSmoothConfiguration⟩
  have hOC := (Fact.out : OperatorsTendstoModGauge) r s V X P 𝒜 B 𝒟.metric hP 𝒟.isSmoothFamily_metric ι l Bn _ _ B' z'.time z'.configuration S g hc hev
  have hT0 := (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B (𝒟.metric 0) hP
  have hgA : gaugeAction P.positiveAction = fun g v => P.groupAction g v := hT0.2.2.1.2.2.1
  have hgM : gaugeAction P.negativeAction = fun g v => P.groupAction g v := hT0.2.2.1.2.2.2.1
  have hsmΦ : ∀ᶠ n in (l : Filter ι), 𝒜.IsSmooth (z n).configuration.matterField := hev.mono fun n hn => hn.2.isSmoothSection.1
  have hΦ : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.positiveAction) (fun n => (z n).configuration.matterField) z'.configuration.matterField := by rw [hgA]; exact hc.tendsto_matterField
  have h1 := (hOC.2.2.2.1 _ _ hsmΦ hΦ).1
  have hsmD : ∀ᶠ n in (l : Filter ι), 𝒜.IsSmooth fun a => P.chiralOperator ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) ((z n).configuration.matterField a) :=
    hev.mono fun n hn => ((hasSmoothOperations_of_fact ((Bn n).metric 𝒟.metric (z n).time) 1 hP).isSmoothSection_chiralOperator hn.2.isConnection hn.2.isSmoothSection).1
  have h1' : TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.positiveAction)
      (fun n a => P.chiralOperator ((𝒟.metric (z n).time).frame a) ((z n).configuration.potential a) ((z n).configuration.matterField a))
      (fun a => P.chiralOperator ((𝒟.metric z'.time).frame a) (z'.configuration.potential a) (z'.configuration.matterField a)) := by
    rw [hgA]; rw [hgM] at h1; exact h1
  have h2 := (hOC.2.2.2.1 _ _ hsmD h1').2
  rw [hgA] at h2
  have hR := tendstoSectionsModGauge_wordCombination_fst p hval hγ fun a => (hc.tendsto_matterField a).isOpen
  have hchiral := (hasSmoothOperations_of_fact (B'.metric 𝒟.metric z'.time) 1 hP).isSmoothSection_chiralSpinorDeriv hz'c.1.isConnection ((hasSmoothOperations_of_fact (B'.metric 𝒟.metric z'.time) 1 hP).isSmoothSection_chiralOperator hz'c.1.isConnection hz'c.1.isSmoothSection)
  have hU := isSmoothSection_wordCombination_fst hP (B'.metric 𝒟.metric z'.time) hz'c (thickening_isAdmissible_of_hasSameSpinTransitions B'.2.1 hp) z'.spinorParameter
  intro a
  refine eqOn_chartTarget_of_eqOn_chartTargetOver_compl (S := S) ((hchiral.1 a).continuousOn) ((hU.1 a).continuousOn) fun x hx => ?_
  exact tendsto_nhds_unique ((SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (h2 a) x hx).congr' (hz.mono fun n hn =>
    congrArg (P.groupAction (g n a x)) (hn.1.chiralOperatorAdjoint_chiralOperator_eq a x hx.1))) (SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hR a) x hx)

end

end LimitOfSolutions
end MonopoleEquations
