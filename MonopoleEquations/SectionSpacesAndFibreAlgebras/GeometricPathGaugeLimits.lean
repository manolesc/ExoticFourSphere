import MonopoleEquations.SectionSpacesAndFibreAlgebras.GeometricPathConvergence
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ThickeningSmoothConvergence
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace RealFourSpace X] [IsManifold (𝓡 4) ∞ X]
  [MeasurableSpace X] [BorelSpace X] {𝒜 : FiniteAtlas X} {P : QuaternionicRepresentation r s V} {B : LiftedPrincipalBundle P 𝒜} {𝒟 : DeformationPath B}
  {p : ThickeningChoice 𝒜 r s V} {b ε δ δ' : ℝ} {𝒮 : B.ScaledSystem} {Θ : B.SectionThickening p.numWords} {σ : ℝ → B.configCocycle.smoothSections → B.equationCocycle.smoothSections}
  {κ : ℝ → B.configCocycle.smoothSections → RealCoordinateSpace p.extension.numConstraints}

theorem GeometricPathSetting.matterField_mem_positiveSections [Fact GeometricSystemCorrespondence] (C : GeometricPathSetting 𝒟 p b ε δ δ' 𝒮 Θ σ κ) (t : ℝ) (u : B.configCocycle.smoothSections) :
    (𝒟.configuration t u.1).matterField ∈ B.positiveActionCocycle.smoothSections :=
  ⟨(((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P C.representation_valid B 𝒟 𝒮 C.isGeometric t).1 u).isSmoothSection, fun a x hx => by
    simp [DeformationPath.configuration, u.2.2 a x hx]⟩

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡 4) ∞ X] [MeasurableSpace X] [BorelSpace X]
  [FiniteDimensional ℝ V] in
theorem isGauge_of_isomorphism {g : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (h : IsBundleIsomorphism B B g) : B.IsGaugeTransformation g :=
  ⟨fun a => (h.1 a).contDiffOn, fun a => (h.1 a).mem_unitary, h.2⟩

theorem GeometricPathSetting.exists_gauge_act_eq_gaugeTransform_comp [Fact GeometricSystemCorrespondence] [Fact GeometricThickeningFormulas] [Fact ThickenedZeroIffSolution] [Fact TopologicalChargeIndepConnection] [Fact SolutionsNaturalUnderBundleIso] [Fact CurvatureGaugeCovariant]
    (C : GeometricPathSetting 𝒟 p b ε δ δ' 𝒮 Θ σ κ) (hB : GaugeEquivalentOffFinite B B) {t : ℝ} {u : B.configCocycle.smoothSections} {ξ : B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords}
    (hR : Θ.IsRegularRegionPoint 𝒮 σ κ p.constraintIndex 7 (𝒮.configScale.completedDomain (7 + 1) (𝒟.boundedRegion p.extension b δ')) ε t u ξ) (ht : t ∈ Icc (0 : ℝ) 1)
    {B' : B.EquivalentOffFinite} {h k : 𝒜.LocalFamily (GaugeAmbientAlgebra r s)} (hh : IsBundleIsomorphism B B'.1 h) (hk : IsBundleIsomorphism B'.1 B k) :
    ∃ w ∈ 𝒮.gaugeGroup, ∀ a, ∀ x ∈ 𝒜.chartTarget a,
      (𝒟.configuration t (𝒮.gaugeAction t w u).1).potential a x =
        gaugeTransform ((𝒟.metric t).frame a) (k a) (gaugeTransform ((𝒟.metric t).frame a) (h a) ((𝒟.configuration t u.1).potential a)) x ∧
      (𝒟.configuration t (𝒮.gaugeAction t w u).1).matterField a x = P.groupAction (k a x) (P.groupAction (h a x) ((𝒟.configuration t u.1).matterField a x)) ∧
      ‖(𝒟.configuration t (𝒮.gaugeAction t w u).1).matterField a x‖ ≤ b ∧
      ‖selfDualFieldStrength ((𝒟.metric t).frame a) ((𝒟.configuration t (𝒮.gaugeAction t w u).1).potential a) x‖ ≤ b ∧
      (Θ.extendedGaugeAction w ξ).1.1 a x = P.chiralOperator ((𝒟.metric t).frame a) ((𝒟.configuration t (𝒮.gaugeAction t w u).1).potential a)
        ((𝒟.configuration t (𝒮.gaugeAction t w u).1).matterField a) x := by
  obtain ⟨g1, g2, g3, hregFrame⟩ := (C.isRegularRegionPoint_iff _ _ _).1 hR
  have N := (Fact.out : SolutionsNaturalUnderBundleIso) X 𝒜 r s V P C.representation_valid B 𝒟 p C.chosen.isAdmissible_and_bounds.1 C.chosen.extension_isAdmissible_onRegion
  have hg : IsBundleIsomorphism B B fun a x => k a x * h a x := (N ⟨B, hB⟩ B' h hh).2.1 ⟨B, hB⟩ k hk
  obtain ⟨w, hw, hwg⟩ := ((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P C.representation_valid B 𝒟 𝒮 C.isGeometric t).2.2.1 _ (isGauge_of_isomorphism hg)
  have hE := C.thickenedState_act_eqOn_gauge (isGauge_of_isomorphism hg) hwg t u ξ
  obtain ⟨-, -, -, -, n5, n6⟩ := ((N ⟨B, hB⟩ ⟨B, hB⟩ _ hg).2.2 _ g2).2 _ (C.matterField_mem_positiveSections t _) hE
  have hδ := C.chosen.isAdmissible_and_bounds.2.2.2.2.1
  obtain ⟨q1, -, -, q4, -⟩ := C.chosen.good_region _ _ (n6 b ε (isRegular_of_isSolution C.representation_valid hB g1 g2 hregFrame))
    (show t ∈ _ from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  refine ⟨w, hw, fun a x hx => ⟨?_, ?_, (q1 a x hx).le, q4 a x hx, ?_⟩⟩
  · refine (hE.2.1 a hx).trans ?_
    exact (((Fact.out : CurvatureGaugeCovariant) r s _ _ _ _ ((𝒟.metric t).frame_isSmoothOn a) (g2.isSmoothConfiguration.isConnection.smooth a) (hh.1 a)).2.2.2.1
      _ (hk.1 a) hx).symm
  · refine (hE.2.2.1 a hx).trans ?_
    change P.groupAction (k a x * h a x) _ = _
    rw [C.representation_valid.groupAction_mul]; rfl
  · have e1 := n5 a hx
    rw [transportMetric_self, ← g3] at e1
    refine (C.negativeAction_apply_eq_act hwg _ a x hx).trans (Eq.trans e1.symm ?_)
    exact indicator_of_mem hx _

theorem GeometricPathSetting.exists_tendsto_point_of_bounded_section [Fact GeometricSystemCorrespondence] [Fact GeometricThickeningFormulas] [Fact ThickenedZeroIffSolution] [Fact TopologicalChargeIndepConnection] [Fact SolutionsNaturalUnderBundleIso] [Fact CurvatureGaugeCovariant]
    [Fact ThickenedSolutionHasSectionRepresentative] [Fact TendstoAfterGaugeIsomorphism] [Fact ScaleConvergenceIffSmoothConvergence] [Fact BundleCocyclesOrthogonal] [Fact HasAssociatedBundleCocycles] [Fact ContinuousExtensionProperties] [Fact ExistsLevelCompletion]
    [Fact LevelCompletionGlobalAxioms] [Fact LevelCompletionExtendsSmoothData] [Fact ScaledSystemValid] [Fact TendstoSmoothLocallyProperties] [Fact UniformContDiffBoundClosure]
    {k : ℕ} {Y : Type} [TopologicalSpace Y] {K : FibredBundleSection k Y} {u : K.chartIndexType → Y → B.configCocycle.smoothSections}
    {ξ : K.chartIndexType → Y → B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords} {χ : K.chartIndexType → Y → Fin k → B.negativeActionCocycle.smoothSections × RealCoordinateSpace p.numWords × RealCoordinateSpace p.numWords}
    (C : GeometricPathSetting 𝒟 p b ε δ δ' 𝒮 Θ σ κ) (hB : GaugeEquivalentOffFinite B B)
    (L : Θ.IsRegionLift 𝒮 σ κ p.constraintIndex 7 (𝒮.configScale.completedDomain (7 + 1) (𝒟.boundedRegion p.extension b δ')) ε K u ξ χ)
    (l : Ultrafilter (K.chartIndexType × Y)) (c : ℝ) (hc : c < ε ^ 2)
    (hev : ∀ᶠ q in (l : Filter (K.chartIndexType × Y)), q.2 ∈ (K.chart q.1).source ∧ K.time q.2 ∈ Icc (0 : ℝ) 1 ∧
      ‖K.localSection q.1 q.2‖ ^ 2 ≤ c) (B' : B.EquivalentOffFinite) (z' : StabilizedConfiguration 𝒜 r s V p.numWords) (g : K.chartIndexType × Y → 𝒜.LocalFamily (GaugeAmbientAlgebra r s))
    (m : X → GaugeFactor r s → ℕ) (T : IsSolutionFamilyLimit (l : Filter (K.chartIndexType × Y)) 𝒟 p (fun _ => ⟨B, hB⟩)
      (fun q => 𝒟.thickenedState (K.time q.2) (u q.1 q.2) (ξ q.1 q.2)) B' z' ∅ g m) :
    ∃ y, Tendsto Prod.snd (l : Filter (K.chartIndexType × Y)) (𝓝 y) := by
  have N := (Fact.out : SolutionsNaturalUnderBundleIso) X 𝒜 r s V P C.representation_valid B 𝒟 p C.chosen.isAdmissible_and_bounds.1 C.chosen.extension_isAdmissible_onRegion
  have ht : Tendsto (fun q : K.chartIndexType × Y => K.time q.2) l (𝓝 z'.time) := T.tendstoModGauge.tendsto_time
  obtain ⟨h, hiso, hcv⟩ := (Fact.out : TendstoAfterGaugeIsomorphism) X 𝒜 r s V P C.representation_valid B 𝒟 C.atlas_star _ l (fun _ => ⟨B, hB⟩)
    (fun q => K.time q.2) (fun q => 𝒟.configuration (K.time q.2) (u q.1 q.2).1) B' z'.time z'.configuration g
    (.of_forall fun q => ((Fact.out : GeometricSystemCorrespondence) X 𝒜 r s V P C.representation_valid B 𝒟 𝒮 C.isGeometric _).1 _) T.tendstoModGauge
  obtain ⟨n0, h0⟩ := hiso.exists
  have hk := (N ⟨B, hB⟩ B' _ h0).1
  generalize (fun a x => Star.star (h n0 a x)) = k0 at hk
  have hk' := (N B' ⟨B, hB⟩ _ hk).1
  obtain ⟨s0, N0⟩ := (N B' ⟨B, hB⟩ _ hk).2.2 z' T.isSolution_limit
  obtain ⟨u₀, ξ₀, e0, s1, e1, -⟩ := (Fact.out : ThickenedSolutionHasSectionRepresentative) X 𝒜 r s V P C.representation_valid B 𝒟 p C.chosen.isAdmissible_and_bounds.1 C.chosen.extension_isAdmissible_onRegion _ s0
  change (𝒟.thickenedState z'.time u₀ ξ₀).EqOnTargets _ at e0
  change (𝒟.thickenedState z'.time u₀ ξ₀).IsSolution _ _ _ at s1
  change _ = (𝒟.thickenedState z'.time u₀ ξ₀).stabilizedSection _ at e1
  obtain ⟨-, n2, n3, -⟩ := N0 _ s1.matterField_mem_smoothSections e0
  have hstep := fun (q : K.chartIndexType × Y) (hq : (q.2 ∈ (K.chart q.1).source ∧ K.time q.2 ∈ Icc (0 : ℝ) 1 ∧
      ‖K.localSection q.1 q.2‖ ^ 2 ≤ c) ∧ IsBundleIsomorphism B B'.1 (h q)) => C.exists_gauge_act_eq_gaugeTransform_comp hB (L.mem_region_and_isFrame _ _ hq.1.1).1 hq.1.2.1 hq.2 hk
  choose! w hw hws using hstep
  have hev2 := hev.and hiso
  have hcu : 𝒮.configScale.TendstoInAllNorms l (fun q : K.chartIndexType × Y => 𝒮.gaugeAction (K.time q.2) (w q) (u q.1 q.2)) u₀ := by
    refine (C.tendstoInAllNorms_config_iff_potential_matterField ht _ _).2 fun a => ⟨?_, ?_⟩
    · refine tendstoSmoothLocally_congr (tendstoSmoothLocally_gaugeTransform (tendstoSmoothLocally_comp_tendsto (isOpen_chartTarget a) (F := fun t => (𝒟.metric t).frame a) (𝒟.isSmoothFamily_metric a) ht)
        (hk.1 a).contDiffOn (hk'.1 a).contDiffOn (hcv a).1) (hev2.mono fun q hq x hx => (hws q hq a x hx).1)
        (e0.2.1 a)
    · exact tendstoSmoothLocally_congr (tendstoSmoothLocally_bilin (ContinuousLinearMap.id ℝ (V →L[ℝ] V))
        (tendstoSmoothLocally_const (isOpen_chartTarget a) (C.representation_valid.contDiff_groupAction.comp_contDiffOn (hk.1 a).contDiffOn)) (hcv a).2)
        (hev2.mono fun q hq x hx => (hws q hq a x hx).2.1) (e0.2.2.1 a)
  have hcξ : Θ.sectionScale.TendstoInAllNorms l (fun q : K.chartIndexType × Y => (Θ.extendedGaugeAction (w q) (ξ q.1 q.2)).1) ξ₀.1 := by
    refine (C.tendstoInAllNorms_negative_iff _ _).2 fun a => tendstoSmoothLocally_congr (C.tendsto_firstOrderOperator_and_selfDualCurvature ht hcu a).1
      (hev2.mono fun q hq x hx => (hws q hq a x hx).2.2.2.2) fun x hx => ?_
    exact (congrFun (congrFun (congrArg Prod.fst e1) a) x).trans (indicator_of_mem hx _)
  have ht' : z'.time ∈ Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto ht (hev.mono fun q hq => hq.2.1)
  obtain ⟨Ω', hΩ, hcl, hd⟩ := C.chosen.exists_closed_domain_thickenedInterval
  have hδ := C.chosen.isAdmissible_and_bounds.2.2.2.2.1
  have hreg : ∀ q : K.chartIndexType × Y, q.2 ∈ (K.chart q.1).source →
      MemThickenedRegion 𝒟 p b ε ⟨B, hB⟩ (𝒟.thickenedState (K.time q.2) (u q.1 q.2) (ξ q.1 q.2)) := fun q hq => by
    obtain ⟨g1, g2, -, hregFrame⟩ := (C.isRegularRegionPoint_iff _ _ _).1 (L.mem_region_and_isFrame _ _ hq).1
    exact isRegular_of_isSolution C.representation_valid hB g1 g2 hregFrame
  have hdom : (z'.time, p.extension.blockSqNorms (B'.metric 𝒟.metric z'.time) z'.configuration) ∈ Ω' :=
    hcl.mem_of_tendsto (ht.prodMk_nhds T.tendsto_blockSqNorms) (hev.mono fun q hq => hd _ _ (hreg q hq.1)
      (show K.time q.2 ∈ _ from ⟨by linarith [hq.2.1.1], by linarith [hq.2.1.2]⟩))
  have hn : z'.normSq (B'.metric 𝒟.metric) ≤ c := by
    refine le_of_tendsto T.tendsto_normSq (hev.mono fun q hq => ?_)
    obtain ⟨r1, r2, r3⟩ := L.mem_region_and_isFrame _ _ hq.1
    have := innerProduct_self_eq_norm_sq_of_frame Θ r2 r1.2.1.2.1 _ r3
    rw [C.innerProduct_eq_extendedInner, ((C.isRegularRegionPoint_iff _ _ _).1 r1).2.2.1] at this
    exact this.le.trans hq.2.2
  have hR : Θ.IsRegularRegionPoint 𝒮 σ κ p.constraintIndex 7 (𝒮.configScale.completedDomain (7 + 1) (𝒟.boundedRegion p.extension b δ')) ε z'.time u₀ ξ₀ := by
    refine (C.isRegularRegionPoint_iff _ _ _).2 ⟨⟨?_, ⟨by linarith [ht'.1, C.smallRadius_pos], by linarith [ht'.2, C.smallRadius_pos]⟩, fun a x hx => ⟨?_, ?_⟩⟩,
      s1, e1, (n2.le.trans hn).trans_lt hc⟩
    · rw [← n3] at hdom; exact hΩ hdom
    · exact (le_of_tendsto (tendsto_apply_of_tendstoSmoothLocally ((C.tendstoInAllNorms_config_iff_potential_matterField ht _ _).1 hcu a).2 x hx).norm
        (hev2.mono fun q hq => (hws q hq a x hx).2.2.1)).trans_lt (lt_add_one b)
    · exact (le_of_tendsto ((C.tendsto_firstOrderOperator_and_selfDualCurvature ht hcu a).2 x hx).norm
        (hev2.mono fun q hq => (hws q hq a x hx).2.2.2.1)).trans_lt (lt_add_one b)
  refine L.exists_tendsto_of_tendsto_region l w z'.time u₀ ξ₀ (hev2.mono fun q hq => ⟨hq.1.1, hw q hq⟩) hR ht (tendsto_level_of_tendstoInAllNorms hcu _) ?_
  refine (tendsto_level_of_tendstoInAllNorms hcξ _).prodMk_nhds ?_
  have e2 : ξ₀.2 = (z'.spinorParameter, z'.curvatureParameter) := Prod.ext e0.2.2.2.1 e0.2.2.2.2
  rw [e2]
  exact T.tendsto_parameters.1.prodMk_nhds T.tendsto_parameters.2

end ThickeningSmoothConvergence
end MonopoleEquations
