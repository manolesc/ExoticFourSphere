import MonopoleEquations.BubblingCompactness.LocalConfigurationLimitSections
import MonopoleEquations.BubblingCompactness.CurvatureEstimatesFromInequalities
import MonopoleEquations.BubblingCompactness.LocalLimitConcentrationFiniteness
import MonopoleEquations.BubblingCompactness.UniformContDiffBoundComp
open scoped ContDiff Topology RealInnerProductSpace Manifold Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace LocalConfigurationLimit

def fieldAndSubwords {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ} {V : Type}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p : ThickeningChoice 𝒜 r s V) : List (OperatorWord 𝒜 r s V) :=
  .field :: (List.finRange p.numWords).flatMap fun i => (p.word i).subwords

theorem mem_wordList_iff {X : Type} [TopologicalSpace X] [ChartedSpace RealFourSpace X] {𝒜 : FiniteAtlas X} {r s : ℕ}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (p : ThickeningChoice 𝒜 r s V) (w : OperatorWord 𝒜 r s V) :
    w ∈ fieldAndSubwords p ↔ w = .field ∨ ∃ i, w ∈ (p.word i).subwords := by
  simp [fieldAndSubwords, List.mem_flatMap]

theorem mem_range_list_get_iff {α : Type} (L : List α) (w : α) : w ∈ range L.get ↔ w ∈ L := by
  rw [List.mem_iff_get]; rfl

end LocalConfigurationLimit

open LocalConfigurationLimit in
theorem thickeningConverges [Fact LocalDifferentialInequalitySystem] [Fact ExistsSpinGaugeSplitting] [Fact ExistsDiagonalRepresentation] [Fact FieldSpinorLocalCompactness] [Fact GlobalConcentrationSetFinite]
    [Fact ExistsLimitWithEnergyAtoms] [Fact TopologicalChargeEventuallyConst] [Fact IsoOverProperties] [Fact AssociatedSectionConverges] [Fact WordValuesAreSections] [Fact SourcesAreSmoothSections]
    [Fact DeformationOperatorGlobalProperties] [Fact TendstoSmoothLocallyProperties] [Fact GaugeInvariantsConverge] : ExistsLimitOfBoundedStabilizedSolutions := by
  intro r s V _ _ _ X _ _ _ _ _ _ _ P 𝒜 B 𝒟 hP p κ hStar hp hpx ι l Bn z hz
  have hIcc : ∀ᶠ i in (l : Filter ι), (z i).time ∈ Icc (-1 : ℝ) 2 := hz.mono fun i hi => hi.2.1
  obtain ⟨t', ht'I, ht'⟩ : ∃ t' ∈ Icc (-1 : ℝ) 2, Tendsto (fun i => (z i).time) (l : Filter ι) (𝓝 t') :=
    isCompact_Icc.ultrafilter_le_nhds (l.map fun i => (z i).time)
      (Filter.le_principal_iff.2 (Filter.mem_map.2 hIcc))
  obtain ⟨Lp, Lm, Gp, Sp, Sminus₀, hW⟩ := (Fact.out : ExistsSpinGaugeSplitting) r s V P (fun _ => 0) hP
  set L := fieldAndSubwords p with hL
  have hrange : ∀ w, w ∈ range L.get ↔ w = .field ∨ ∃ i, w ∈ (p.word i).subwords := fun w => by
    rw [mem_range_list_get_iff, hL, mem_wordList_iff]
  have hb0 : 0 < L.length := by simp [hL, fieldAndSubwords]
  obtain ⟨actN, ρN, hactN, hρN, -, hcompr, hD⟩ :=
    (Fact.out : ExistsDiagonalRepresentation) r s L.length (DeformationDomainFiber r s V) Gp Lp hW.isSmoothOrthogonalAction_domain hW.isSkewAdjointRepresentation_domain
  have hTL : HasLocalCurvatureEstimates 𝒟 p κ L.get ρN := hasLocalCurvatureEstimates_of_localDifferentialInequalitySystem 𝒟 hP p κ hp hpx hW L.get ρN hρN hcompr hrange
  have hfr : ∀ a, TendstoSmoothLocally (l : Filter ι) (𝒜.chartTarget a) (fun i => (𝒟.metric (z i).time).frame a) ((𝒟.metric t').frame a) :=
    tendstoSmoothLocally_frame_of_tendsto 𝒟.metric 𝒟.isSmoothFamily_metric _ t' ht'
  have hPL := finite_concentrationSet_and_jet_bounds hP hactN hρN hW.domainRepresentation_eq hD hTL hz ⟨0, hb0⟩ rfl t' hfr
  have hSib : ConvergentFrameFamily (l : Filter ι) (𝒟.metric t') (fun i => (Bn i).metric 𝒟.metric (z i).time) (fun i => (z i).configuration) :=
    ⟨hfr, hz.mono fun i hi => ⟨OffFiniteEquivalenceConvergence.hasSameSpinAndCocycleDefect_of_gaugeEquivalentOffFinite hP (Bn i).2, hi.1.isSmoothConfiguration⟩⟩
  obtain ⟨S, hS⟩ := (Fact.out : GlobalConcentrationSetFinite) X r s V P 𝒜 B ι l (𝒟.metric t') (fun i => (Bn i).1)
    (fun i => (Bn i).metric 𝒟.metric (z i).time) (fun i => (z i).configuration) hP hSib fun a => ⟨(hPL a).1, (hPL a).2.1⟩
  have hS' : ∀ a, 𝒜.chartTargetOver (↑S) a = concentrationSet l (fun i => (localConfigurationSeq 𝒟 p z a i).fieldStrengthNormSq) (𝒜.chartTarget a) := hS
  have hcompl : ∀ a, 𝒜.chartTargetOver (↑S)ᶜ a = 𝒜.chartTarget a \ concentrationSet l (fun i => (localConfigurationSeq 𝒟 p z a i).fieldStrengthNormSq) (𝒜.chartTarget a) :=
    fun a => by rw [chartTargetOver_compl, hS' a]
  have hball : ∀ q ∈ S, ∃ a, q ∈ (𝒜.chart a).source ∧ ∃ R κ E,
      BoundedEnergyOnBall l (localConfigurationSeq 𝒟 p z a) (𝒜.chart a q) R ((𝒟.metric t').frame a) κ E := fun q _ => by
    obtain ⟨R, -, -, -, κ₂, E, hB⟩ := (hPL (𝒜.chartIndex q)).2.2.2.2 _
      ((𝒜.chart _).map_source (𝒜.exists_mem_chart_source q).choose_spec)
    exact ⟨𝒜.chartIndex q, (𝒜.exists_mem_chart_source q).choose_spec, R, κ₂, E, hB⟩
  obtain ⟨B', c', g, m, hRC, hGC, hmR, hm0, hAt, -, hlev⟩ := (Fact.out : ExistsLimitWithEnergyAtoms) X r s V P 𝒜 B 𝒟.metric ι l Bn
    (fun i => (z i).time) t' (fun i => (z i).configuration) S hP hStar 𝒟.isSmoothFamily_metric ht' (hz.mono fun i hi => hi.1.isSmoothConfiguration)
    (fun a => by rw [hcompl a]; exact (hPL a).2.1)
    (fun a q hq => (hPL a).2.2.2.1 q (chartTargetOver_subset 𝒜 _ a hq)) hball
  have hmne : ∀ q ∈ S, m q ≠ 0 := fun q hq hm => by
    have hsrc : q ∈ (𝒜.chart (𝒜.chartIndex q)).source := (𝒜.exists_mem_chart_source q).choose_spec
    refine hm0 q hq hm (𝒜.chartIndex q) hsrc ?_
    have := chart_mem_chartTargetOver 𝒜 (S := (↑S : Set X)) hq hsrc
    rw [hS' (𝒜.chartIndex q)] at this; exact this
  have hLC := (Fact.out : TopologicalChargeEventuallyConst) X r s V P 𝒜 B ι l (fun i => 𝒟.metric (z i).time) (𝒟.metric t')
    (fun i => (z i).configuration) hP hfr
  have hsum : ∀ f, 0 ≤ ∑ q ∈ S, (m q f : ℝ) := fun f => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨B', t', c', S, g, m, hRC, hAt hmne, fun f => ?_, ht'I, hmR, fun f hf => ?_, ?_⟩
  · have hge : ∀ᶠ i in (l : Filter ι), (𝒟.metric t').topologicalCharge f (𝒟.referencePotential t') ≤
        ((Bn i).metric 𝒟.metric (z i).time).topologicalCharge f (z i).configuration.potential := by
      filter_upwards [hz, hLC] with i hi hc
      rw [← hc (𝒟.referencePotential (z i).time) (𝒟.referencePotential t') (𝒟.isConnection_referencePotential _) (𝒟.isConnection_referencePotential _) f]
      exact hi.2.2.2.2.2.1 f
    have := ge_of_tendsto (hlev f) hge
    linarith [hsum f]
  · have hcst : ∀ᶠ i in (l : Filter ι), ((Bn i).metric 𝒟.metric (z i).time).topologicalCharge f (z i).configuration.potential =
        (𝒟.metric t').topologicalCharge f (𝒟.referencePotential t') := hf.mono fun i h => h _ (𝒟.isConnection_referencePotential t')
    have := tendsto_nhds_unique (hlev f) (tendsto_const_nhds.congr' (hcst.mono fun _ h => h.symm))
    linarith
  · intro i w hw
    obtain ⟨b, hb⟩ := (hrange w).2 (Or.inr ⟨i, hw⟩)
    have hOp := (Fact.out : SourcesAreSmoothSections) r s V X P 𝒜 B (𝒟.metric 0) hP
    have hwB : w.IsAdmissible B := ((hOp.2.1 (p.word i) (hp.2.1 i)).2 w hw).1
    have hval : B'.1.positiveFieldCocycle.IsOrthogonalCocycle := ((Fact.out : DeformationOperatorGlobalProperties) r s V X P 𝒜 B'.1 (B'.metric 𝒟.metric 0) hP).1
    have hsec : ∀ᶠ j in (l : Filter ι),
        ((Bn j).metric 𝒟.metric (z j).time).wordValue p.shift (z j).configuration w ∈ (Bn j).1.positiveFieldCocycle.smoothSections := by
      filter_upwards [hz] with j hj
      exact (((Fact.out : WordValuesAreSections) r s V X P 𝒜 (Bn j).1 ((Bn j).metric 𝒟.metric (z j).time) hP p.shift (z j).configuration hp.1
        ⟨hj.1.isSmoothConfiguration, hj.1.matterField_mem_smoothSections⟩).1 w ((hOp.2.1 w hwB).1 _ (Bn j).2.1)).1
    refine exists_section_tendsto_of_chartwise_tendsto hP hW.isSmoothOrthogonalAction_domain.contDiff.continuous hW.domainAction_eq 𝒟.metric Bn _ _ B' t' c' S g hRC hval _ hsec fun a => ?_
    obtain ⟨F, hF1, hF2⟩ := exists_contDiffOn_tendstoSmoothLocally_gaugeAction hP hW.isSmoothOrthogonalAction_domain hW.domainAction_eq (localConfigurationSeq 𝒟 p z a) (fun j => g j a) (isOpen_chartTarget 𝒜 a)
      (finite_chartTargetOver 𝒜 S.finite_toSet a) (chartTargetOver_subset 𝒜 _ a) ((𝒟.metric t').frame a) (c'.potential a) (c'.matterField a)
      ((𝒟.metric t').frame_isSmoothOn a) (hRC.limit_isConfiguration.isConnection.smooth a) (by have := hGC a; rwa [chartTargetOver_compl] at this)
      (fun j => ((Bn j).metric 𝒟.metric (z j).time).wordValue p.shift (z j).configuration w a)
      (fun x hx => by
        have := exists_ball_eventually_bound_iteratedCovariantDerivAlong hD hTL hz a hx.1 ((hPL a).2.2.1 x (by rw [← hS' a]; exact hx)) b
        simpa only [wordValuesSeq_apply, hb] using this)
      (fun z0 hz0 => by
        obtain ⟨R, hR, -, hk, -⟩ := (hPL a).2.2.2.2 z0 (chartTargetOver_subset 𝒜 _ a hz0)
        have := exists_punctured_ball_bound_iteratedCovariantDerivAlong hD hTL hz a (chartTargetOver_subset 𝒜 _ a hz0) ⟨R, hR, hk⟩ b
        simpa only [wordValuesSeq_apply, hb] using this)
    exact ⟨F, hF1, by rw [chartTargetOver_compl]; exact hF2⟩

instance instFactThickenedLimitExists
    [Fact LocalDifferentialInequalitySystem] [Fact ExistsSpinGaugeSplitting] [Fact ExistsDiagonalRepresentation] [Fact FieldSpinorLocalCompactness] [Fact GlobalConcentrationSetFinite]
    [Fact ExistsLimitWithEnergyAtoms] [Fact TopologicalChargeEventuallyConst] [Fact IsoOverProperties] [Fact AssociatedSectionConverges] [Fact WordValuesAreSections] [Fact SourcesAreSmoothSections]
    [Fact DeformationOperatorGlobalProperties] [Fact TendstoSmoothLocallyProperties] [Fact GaugeInvariantsConverge] : Fact ExistsLimitOfBoundedStabilizedSolutions := ⟨thickeningConverges⟩

end MonopoleEquations
