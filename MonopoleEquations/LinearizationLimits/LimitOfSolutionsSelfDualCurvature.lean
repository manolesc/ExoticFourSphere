import MonopoleEquations.LinearizationLimits.LimitOfSolutionsConstraintEquation
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LimitOfSolutions
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X]
  [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X] {P : QuaternionicRepresentation r s V} {𝒜 : FiniteAtlas X}
  {B : LiftedPrincipalBundle P 𝒜}

theorem gaugePart_apply {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (ρ : SpinGaugeMonoid r s → W →L[ℝ] W)
    (g : GaugeAmbientAlgebra r s) (w : W) : gaugeAction ρ g w = ρ (1, 1, g) w := rfl

theorem snd_snd_sum {N : ℕ} (c : Fin N → ℝ) (v : Fin N → DeformationDomainFiber r s V) :
    (∑ i, c i • v i).snd.snd = ∑ i, c i • (v i).snd.snd := by
  show orthogonalSumSnd _ _ (orthogonalSumSnd _ _ (∑ i, c i • v i)) = ∑ i, c i • orthogonalSumSnd _ _ (orthogonalSumSnd _ _ (v i))
  simp only [map_sum, map_smul]

set_option maxHeartbeats 1600000 in
theorem selfDualCurvature_eq_perturbation_add_of_tendsto [Fact OperatorsTendstoModGauge] [Fact StandardRepresentationsCompatible] [Fact BlockWeightedExtensionIdentities] [Fact HasSmoothOperations] [Fact WordValuesAreSections] [Fact HasSmoothSectionCalculus]
    [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure] [Fact UniformContDiffBoundComp] {𝒟 : DeformationPath B} {p : ThickeningChoice 𝒜 r s V} {ι : Type}
    {l : Ultrafilter ι} {Bn : ι → B.EquivalentOffFinite} {z : ι → StabilizedConfiguration 𝒜 r s V p.numWords} {B' : B.EquivalentOffFinite} {z' : StabilizedConfiguration 𝒜 r s V p.numWords}
    {S : Finset X} {g : ι → 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hP : P.IsQuaternionicUnitary) (hpx : p.extension.IsAdmissible P) (hp : p.IsAdmissible B)
    (hc : TendstoModGaugeOffFinite (l : Filter ι) 𝒟.metric Bn (fun n => (z n).time) (fun n => (z n).configuration) B' z'.time z'.configuration S g)
    (hz : ∀ᶠ n in (l : Filter ι), (z n).IsSolution ((Bn n).metric 𝒟.metric) 𝒟.coupling 𝒟.perturbation ∧ (z n).time ∈ Icc (-1 : ℝ) 2)
    (hz'c : (B'.metric 𝒟.metric z'.time).IsSmoothConfigurationSection z'.configuration)
    (hval : ∀ i, TendstoSectionsModGauge (l : Filter ι) S g P.positiveGaugeAction
      (fun n => ((Bn n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration (p.word i)) ((B'.metric 𝒟.metric z'.time).wordValue p.shift z'.configuration (p.word i)))
    (hnrm : Tendsto (fun n => p.extension.blockSqNorms ((Bn n).metric 𝒟.metric (z n).time) (z n).configuration) l
      (𝓝 (p.extension.blockSqNorms (B'.metric 𝒟.metric z'.time) z'.configuration)))
    (hγF : Tendsto (fun n => (z n).curvatureParameter) l (𝓝 z'.curvatureParameter)) :
    ∀ a, ∀ x ∈ 𝒜.chartTarget a, p.extension.selfDualCurvatureMinusMoment (B'.metric 𝒟.metric z'.time) (𝒟.coupling z'.time) z'.configuration a x =
      𝒟.perturbation z'.time a x + (p.wordCombination (B'.metric 𝒟.metric z'.time) z'.configuration z'.curvatureParameter a x).snd.snd := by
  have hev : ∀ᶠ n in (l : Filter ι), (z n).time ∈ Icc (-1 : ℝ) 2 ∧ ((Bn n).metric 𝒟.metric (z n).time).IsSmoothConfiguration (z n).configuration :=
    hz.mono fun n hn => ⟨hn.2, hn.1.isSmoothConfiguration⟩
  have hOC := (Fact.out : OperatorsTendstoModGauge) r s V X P 𝒜 B 𝒟.metric hP 𝒟.isSmoothFamily_metric ι l Bn _ _ B' z'.time z'.configuration S g hc hev
  have hT0 := (Fact.out : StandardRepresentationsCompatible) r s V X P 𝒜 B (𝒟.metric 0) hP
  have hgA : gaugeAction P.positiveAction = fun g v => P.groupAction g v := hT0.2.2.1.2.2.1
  have hgS : gaugeAction (selfDualTensorAction (r := r) (s := s)) = fun (g : GaugeAmbientAlgebra r s) w => selfDualTensorMap 1 (InfinitesimalGaugeAlgebra.adjointAction g) w :=
    hT0.2.2.1.2.2.2.2.2.1
  have hdec : ∀ (k : Fin p.extension.numBlocks → ℝ) τ v w, P.scaledMomentMap τ ((∑ β, k β • p.extension.blockProjection β) v) w =
      ∑ β, k β • P.scaledMomentMap τ (p.extension.blockProjection β v) (p.extension.blockProjection β w) :=
    fun k τ v w => (((Fact.out : BlockWeightedExtensionIdentities) r s V P 1 hP p.extension hpx).2.2.2.1 k τ v w).2
  have hτ : Tendsto (fun n => 𝒟.coupling (z n).time) l (𝓝 (𝒟.coupling z'.time)) := (𝒟.contDiff_coupling.continuous.tendsto _).comp hc.tendsto_time
  have hΨ : ∀ β, TendstoSectionsModGauge (l : Filter ι) S g (gaugeAction P.positiveAction) (fun n a x => p.extension.blockProjection β ((z n).configuration.matterField a x))
      (fun a x => p.extension.blockProjection β (z'.configuration.matterField a x)) := fun β => by
    rw [hgA]; exact tendstoSectionsModGauge_comp_equivariantProjection (hpx.blocks.isEquivariantProjection β) hc.tendsto_matterField
  have hT := fun β => (hOC.2.2.2.2 _ _ _ _ (fun _ => 0) 0 hτ (hΨ β)).1
  have ha : ∀ β, Tendsto (fun n => p.extension.blockWeight (p.extension.blockSqNorms ((Bn n).metric 𝒟.metric (z n).time) (z n).configuration) β) l
      (𝓝 (p.extension.blockWeight (p.extension.blockSqNorms (B'.metric 𝒟.metric z'.time) z'.configuration) β)) := fun β =>
    ((((continuous_apply β).comp hpx.contDiff_weight_constraint.1.continuous).tendsto _).comp hnrm)
  have hfP := (hasSmoothOperations_of_fact (B'.metric 𝒟.metric z'.time) (𝒟.coupling z'.time) hP).isSmoothSection_selfDualFieldStrength hz'c.1.isConnection
  have hwt : B'.1.positiveActionCocycle.IsSmoothSection fun a x => p.extension.weightOperator (p.extension.blockSqNorms (B'.metric 𝒟.metric z'.time) z'.configuration) (z'.configuration.matterField a x) :=
    (hasSmoothSectionCalculus (𝒟.metric 0).frameGeometry _ _).isSmoothSection_map (positiveActionCocycle_hom_weight p.extension hpx B'.1 _) hz'c.1.isSmoothSection
  have htm := (hasSmoothOperations_of_fact (B'.metric 𝒟.metric z'.time) (𝒟.coupling z'.time) hP).isSmoothSection_scaledMomentMap hwt hz'c.1.isSmoothSection
  have hUw := isSmoothSection_wordCombination hP (B'.metric 𝒟.metric z'.time) hz'c (thickening_isAdmissible_of_hasSameSpinTransitions B'.2.1 hp) z'.curvatureParameter
  intro a
  have hcL : ContinuousOn (fun x => p.extension.selfDualCurvatureMinusMoment (B'.metric 𝒟.metric z'.time) (𝒟.coupling z'.time) z'.configuration a x) (𝒜.chartTarget a) := by
    simp only [BlockWeightedExtension.selfDualCurvatureMinusMoment]; exact (hfP.1 a).continuousOn.sub (htm.1 a).continuousOn
  have hcU : ContinuousOn (fun x => (p.wordCombination (B'.metric 𝒟.metric z'.time) z'.configuration z'.curvatureParameter a x).snd.snd) (𝒜.chartTarget a) :=
    ((WithLp.continuous_snd 2 _ _).comp (WithLp.continuous_snd 2 _ _)).comp_continuousOn (hUw.1 a).continuousOn
  have hcR : ContinuousOn (fun x => 𝒟.perturbation z'.time a x + (p.wordCombination (B'.metric 𝒟.metric z'.time) z'.configuration z'.curvatureParameter a x).snd.snd) (𝒜.chartTarget a) :=
    ((𝒟.isSmoothSection_perturbation z'.time).1 a).continuousOn.add hcU
  refine eqOn_chartTarget_of_eqOn_chartTargetOver_compl (S := S) hcL hcR fun x hx => ?_
  obtain ⟨ρ, hρ, hun⟩ := hc.eventuallyUnitary a x hx
  have hη : Tendsto (fun n => 𝒟.perturbation (z n).time a x) l (𝓝 (𝒟.perturbation z'.time a x)) := by
    have hca : ContinuousAt (fun q : ℝ × RealFourSpace => 𝒟.perturbation q.1 a q.2) (z'.time, x) :=
      (𝒟.contDiffOn_perturbation a).continuousOn.continuousAt
        ((isOpen_univ.prod (isOpen_chartTarget a)).mem_nhds ⟨mem_univ _, hx.1⟩)
    exact hca.tendsto.comp (hc.tendsto_time.prodMk_nhds tendsto_const_nhds)
  have eL : ∀ n, gaugeAction selfDualTensorAction (g n a x) (p.extension.selfDualCurvatureMinusMoment ((Bn n).metric 𝒟.metric (z n).time) (𝒟.coupling (z n).time) (z n).configuration a x) =
      gaugeAction selfDualTensorAction (g n a x) ((𝒟.metric (z n).time).localSelfDualCurvature (z n).configuration.potential a x) -
      ∑ β, p.extension.blockWeight (p.extension.blockSqNorms ((Bn n).metric 𝒟.metric (z n).time) (z n).configuration) β • gaugeAction selfDualTensorAction (g n a x)
        (P.scaledMomentMap (𝒟.coupling (z n).time) (p.extension.blockProjection β ((z n).configuration.matterField a x)) (p.extension.blockProjection β ((z n).configuration.matterField a x))) := fun n => by
    simp only [BlockWeightedExtension.selfDualCurvatureMinusMoment, BlockWeightedExtension.weightOperator, hdec, gaugePart_apply, map_sub, map_sum, map_smul]
    rfl
  have eL' : p.extension.selfDualCurvatureMinusMoment (B'.metric 𝒟.metric z'.time) (𝒟.coupling z'.time) z'.configuration a x = (𝒟.metric z'.time).localSelfDualCurvature z'.configuration.potential a x -
      ∑ β, p.extension.blockWeight (p.extension.blockSqNorms (B'.metric 𝒟.metric z'.time) z'.configuration) β •
        P.scaledMomentMap (𝒟.coupling z'.time) (p.extension.blockProjection β (z'.configuration.matterField a x)) (p.extension.blockProjection β (z'.configuration.matterField a x)) := by
    simp only [BlockWeightedExtension.selfDualCurvatureMinusMoment, BlockWeightedExtension.weightOperator, hdec]
    rfl
  have hL : Tendsto (fun n => gaugeAction selfDualTensorAction (g n a x)
      (p.extension.selfDualCurvatureMinusMoment ((Bn n).metric 𝒟.metric (z n).time) (𝒟.coupling (z n).time) (z n).configuration a x)) l
      (𝓝 (p.extension.selfDualCurvatureMinusMoment (B'.metric 𝒟.metric z'.time) (𝒟.coupling z'.time) z'.configuration a x)) := by
    rw [eL']
    exact ((SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hOC.1 a) x hx).sub (tendsto_finset_sum _ fun β _ =>
      (ha β).smul (SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hT β a) x hx))).congr fun n => (eL n).symm
  have eR : ∀ᶠ n in (l : Filter ι), gaugeAction selfDualTensorAction (g n a x) (𝒟.perturbation (z n).time a x +
      (p.wordCombination ((Bn n).metric 𝒟.metric (z n).time) (z n).configuration (z n).curvatureParameter a x).snd.snd) = 𝒟.perturbation (z n).time a x +
      ∑ i, (z n).curvatureParameter i • (P.positiveGaugeAction (g n a x) (((Bn n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration (p.word i) a x)).snd.snd :=
    hun.mono fun n hn => by
      rw [hgS]
      simp only [ThickeningChoice.wordCombination, snd_snd_sum, map_add, map_sum, map_smul,
        𝒟.adjointAction_perturbation_eq (z n).time a x (g n a x) (hn.mem_unitary x (mem_ball_self hρ))]
      rfl
  have eR' : 𝒟.perturbation z'.time a x + (p.wordCombination (B'.metric 𝒟.metric z'.time) z'.configuration z'.curvatureParameter a x).snd.snd = 𝒟.perturbation z'.time a x +
      ∑ i, z'.curvatureParameter i • ((B'.metric 𝒟.metric z'.time).wordValue p.shift z'.configuration (p.word i) a x).snd.snd := by
    simp only [ThickeningChoice.wordCombination, snd_snd_sum]
  have hR : Tendsto (fun n => gaugeAction selfDualTensorAction (g n a x) (𝒟.perturbation (z n).time a x +
      (p.wordCombination ((Bn n).metric 𝒟.metric (z n).time) (z n).configuration (z n).curvatureParameter a x).snd.snd)) l
      (𝓝 (𝒟.perturbation z'.time a x + (p.wordCombination (B'.metric 𝒟.metric z'.time) z'.configuration z'.curvatureParameter a x).snd.snd)) := by
    rw [eR']
    have hR0 : Tendsto (fun n => 𝒟.perturbation (z n).time a x + ∑ i, (z n).curvatureParameter i •
        (P.positiveGaugeAction (g n a x) (((Bn n).metric 𝒟.metric (z n).time).wordValue p.shift (z n).configuration (p.word i) a x)).snd.snd) l
        (𝓝 (𝒟.perturbation z'.time a x + ∑ i, z'.curvatureParameter i • ((B'.metric 𝒟.metric z'.time).wordValue p.shift z'.configuration (p.word i) a x).snd.snd)) :=
      hη.add (tendsto_finset_sum _ fun i _ => (tendsto_apply_of_tendsto hγF i).smul
        ((((WithLp.continuous_snd 2 _ _).comp (WithLp.continuous_snd 2 _ _)).tendsto _).comp
          (SmoothLocalConvergenceGaugeFields.tendsto_of_tendstoSmoothLocally (hval i a) x hx)))
    exact hR0.congr' (eR.mono fun n hn => hn.symm)
  have hLR : ∀ᶠ n in (l : Filter ι), gaugeAction selfDualTensorAction (g n a x)
      (p.extension.selfDualCurvatureMinusMoment ((Bn n).metric 𝒟.metric (z n).time) (𝒟.coupling (z n).time) (z n).configuration a x) = gaugeAction selfDualTensorAction (g n a x) (𝒟.perturbation (z n).time a x +
      (p.wordCombination ((Bn n).metric 𝒟.metric (z n).time) (z n).configuration (z n).curvatureParameter a x).snd.snd) :=
    hz.mono fun n hn => congrArg (gaugeAction selfDualTensorAction (g n a x)) (hn.1.curvature_eq a x hx.1)
  exact tendsto_nhds_unique (hL.congr' hLR) hR

end LimitOfSolutions
end MonopoleEquations
