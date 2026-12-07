import MonopoleEquations.ControlledCharts.TubeModelBlendingRegion
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeModelGluing
open BubbleGluing

theorem eventually_parameters_of_eventually {P : Parameters → Prop} (h : ∀ᶠ k in smallRadiusThenLargeLength, P k) : ∀ᶠ c in constantChoiceFilter, P c.parameters :=
  eventually_constantChoiceFilter_iff.2 (h.mono fun _ hk => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => hk)

theorem eventually_one_le_initialDepth : ∀ᶠ c in constantChoiceFilter, 1 ≤ c.initialDepth :=
  eventually_constantChoiceFilter_iff.2 (Eventually.of_forall fun _ => (eventually_ge_atTop 1).mono fun _ h =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => h)

theorem eventually_lt_errorZoneDepth (a : ℝ) : ∀ᶠ L in atTop, a < errorZoneDepth L :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 24)).eventually_gt_atTop a

theorem analyticAt_of_isHolomorphicWithSignAt_one {Φ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (h : IsHolomorphicWithSignAt Φ 1 p) : AnalyticAt ℂ Φ p := by
  rcases h with ⟨-, h, -⟩ | ⟨h, -⟩
  · exact h
  · norm_num at h

theorem det_ne_zero_of_isInvertible {T : RealFourSpace →L[ℝ] RealFourSpace} (h : T.IsInvertible) : T.det ≠ 0 := by
  obtain ⟨e, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero

variable [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] [Fact HolomorphicMapCalculus]

theorem isHolomorphicWithSignAt_one_of_analyticAt {Φ : ComplexTwoSpace → ComplexTwoSpace} {p : ComplexTwoSpace} (han : AnalyticAt ℂ Φ p) (hl : IsSmoothLocalDiffeomorphAt Φ p) :
    IsHolomorphicWithSignAt Φ 1 p := by
  refine Or.inl ⟨rfl, han, fun h0 => ?_⟩
  have hm := ((Fact.out : HolomorphicMapCalculus).smooth_complexLinear_realMap_of_analyticAt (x := complexPairToRealFourSpace p) (by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact han)).2.2.2.1
  rw [realFourSpaceToComplexPair_complexPairToRealFourSpace, h0, norm_zero] at hm
  exact det_ne_zero_of_isInvertible ((Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothNear_of_isSmoothLocalDiffeomorphAt Φ p hl).2.2 (by rw [hm]; norm_num)

end MonopoleEquations.TubeModelGluing

namespace MonopoleEquations.BubbleGluing
open TubeModelGluing

theorem deepTubeCarriesModelFrame [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] [Fact HolomorphicMapCalculus] [Fact ComplexSecondDerivCalculus] [Fact CarriesFrameFunctionProperties]
    [Fact FrameOfMetricCalculus] [Fact InverseSqrtProperties] [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact TubeChartProperties] [Fact PotentialsSmooth]
    [Fact PullbackPotentialEqTubeModel] [Fact GluedFrameSmoothOnPotentialDomain] [Fact GluedStructureEqOffErrorZone] : DeepTubeCarriesModelFrame := by
  filter_upwards [(Fact.out : DepthFunctionProperties), (Fact.out : TubeDepthProperties), eventually_parameters_of_eventually (Fact.out : TubeChartProperties),
    (Fact.out : PotentialsSmooth), (Fact.out : PullbackPotentialEqTubeModel), (Fact.out : GluedFrameSmoothOnPotentialDomain), (Fact.out : GluedStructureEqOffErrorZone), eventually_one_le_initialDepth]
    with c hdep hlam htru hpot hmod hgeo hoff hs1
  obtain ⟨C, -, hgeo⟩ := hgeo
  obtain ⟨hPO, hs0, hA1, -, -, hS2, -, -, hs3, hD⟩ := hdep
  obtain ⟨-, hpot2, -, hpotTube⟩ := hpot
  filter_upwards [hgeo, hoff, eventually_lt_errorZoneDepth ((c.terminalDepth + 1) / 3), eventually_lt_errorZoneDepth (c.initialDepth + 3 / 2),
    eventually_ge_atTop (0 : ℝ)] with L hgL hoL hb3 hb2 hL0
  intro D p hp hreg hcase
  have ht0 : 0 ≤ scaleParameter c L := by unfold scaleParameter; exact inv_nonneg.2 (by linarith)
  obtain ⟨hRo, -, hRR, hjoint⟩ := hpot2 (scaleParameter c L) ht0
  have hG := hgL.2.2
  have hs01 : depthThreshold c.parameters ≤ c.initialDepth := by
    by_cases h : 0 ≤ depthThreshold c.parameters
    · linarith
    · linarith
  have hdd : ∀ E, ∀ q ∈ c.deepLocus E, q ∈ tubeDomain c.parameters E := fun E q hq =>
    ((hD E).2.1 q hq.1 hq.2.1 hq.2.2.1 (by linarith [hq.2.2.2])).1
  have hpd := hdd D p hp
  have hcont : ContinuousAt (tubeChart c.parameters D) p :=
    (IsLocalDiffeomorphAt.contMDiffAt ((hPO.tubesAreOpenCharts D).2.2.2 p hpd)).continuousAt
  have hnReg : ∀ᶠ q in 𝓝 p, tubeChart c.parameters D q ∈ c.potentialDomain (scaleParameter c L) := hcont.eventually (hRo.mem_nhds hreg)
  have hnDeep : ∀ᶠ q in 𝓝 p, q ∈ c.deepLocus D := (hD D).2.2.2.1.mem_nhds hp
  have hrawc : ContinuousAt (tubeLogWeight c.initialDepth D) p := continuousAt_tubeLogWeight hp.1 ((hD D).1 c.initialDepth hs1 p.2 hp.2.1 hp.2.2.1).1
  have hraw3 : c.terminalDepth + 1 < tubeLogWeight c.initialDepth D p := by
    rcases hcase with h | h
    · linarith
    · exact h.1
  have hnRaw : ∀ᶠ q in 𝓝 p, c.terminalDepth + 1 < tubeLogWeight c.initialDepth D q := hrawc.eventually (lt_mem_nhds hraw3)
  have hb0 : 0 < errorZoneDepth L := by linarith
  have hA : IsHolomorphicWithSignAt (tubeChart c.parameters D) 1 p → complexSecondDeriv (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace p) ∈ posDefComplexLinearOperators ∧
      CarriesFrameFunctionAt (potentialFrame (c.tubeModelPotentialOnRealFourSpace L D)) (c.gluedFrame L) (potentialLogVolume (c.tubeModelPotentialOnRealFourSpace L D)) (c.gluedLogVolume L) (realMapOfComplexPairMap (tubeChart c.parameters D)) 1 (complexPairToRealFourSpace p) := by
    intro hhol
    have hsm : IsSmoothNear (c.potential (scaleParameter c L)) (tubeChart c.parameters D p) := isSmoothNear_apply_of_uncurry (hjoint _ (hRR hreg))
    have heq : c.tubeModelPotential (scaleParameter c L) D =ᶠ[𝓝 p] volumeFormPullback (c.potential (scaleParameter c L)) (tubeChart c.parameters D) := by
      filter_upwards [hnDeep, hnRaw] with q hq hr
      have := hmod (scaleParameter c L) D q hq (Or.inl hr.le)
      rw [smoothStep_eq_one_of_one_le (by linarith), sub_self, zero_mul, add_zero] at this
      exact this.symm
    have hna : ∀ᶠ q in 𝓝 p, AnalyticAt ℂ (tubeChart c.parameters D) q := (analyticAt_of_isHolomorphicWithSignAt_one hhol).eventually_analyticAt
    refine carriesFrameFunctionAt_tubeChart_of_eq_pullback c L D p hhol hsm heq (hG _ hreg).1 ?_
    filter_upwards [hnDeep, hnReg, hnRaw, hna] with q hq hqR hqr hqa
    have hE : ∀ E, 2 * errorZoneDepth L < c.depth E (tubeChart c.parameters D q) →
        AnalyticAt ℂ (tubeChart c.parameters E) (tubeChartInv c.parameters E (tubeChart c.parameters D q)) := by
      intro E hE
      by_cases hED : E = D
      · subst hED
        rw [tubeChartInv_tubeChart (hPO.tubesAreOpenCharts E).2.2.1 (hdd E q hq)]
        exact hqa
      · obtain ⟨pE, hpE, hpEu⟩ := ((hlam E).1 _ hqR.1).2.2.1 (by linarith)
        rw [← hpEu, tubeChartInv_tubeChart (hPO.tubesAreOpenCharts E).2.2.1 (hdd E pE hpE)]
        apply analyticAt_of_isHolomorphicWithSignAt_one ((htru E).2.1 pE (hdd E pE hpE) ?_)
        intro hZ
        have hlD : c.depth D (tubeChart c.parameters D q) = tubeLogWeight c.initialDepth D q := ((hlam D).2.1 q hq).1
        obtain ⟨-, hlE2, hlE3⟩ := (hlam E).2.1 pE hpE
        by_cases hnb : ∃ j, D = neighborFace E j
        · obtain ⟨j, hj⟩ := hnb
          have h2 := hlE2 j
          rw [← hj, hpEu, hlD] at h2
          have hbd := (htru E).2.2 pE.2 hZ j
          rw [ConstantChoice.neighbourDepth, smoothRamp_eq_zero_of_le (by linarith)] at h2
          linarith
        · push Not at hnb
          have h3 := hlE3 D (Ne.symm hED) hnb
          rw [hpEu, hlD] at h3
          linarith
    obtain ⟨h1, h2, h3⟩ := hoL _ (hRR hqR) hE
    refine ⟨?_, h3 (hG _ hqR).1⟩
    show frameOfMetric (c.gluedStructureMap L) (c.gluedMetricOperator L) (complexPairToRealFourSpace (tubeChart c.parameters D q)) = inverseSqrt (complexSecondDeriv (c.potentialOnRealFourSpace L) (complexPairToRealFourSpace (tubeChart c.parameters D q)))
    simp only [frameOfMetric, h1, h2]
    rw [show (1 : RealFourSpace →L[ℝ] RealFourSpace) = ContinuousLinearMap.id ℝ RealFourSpace from rfl, ContinuousLinearMap.inverse_id,
      ContinuousLinearMap.id_comp]
  by_cases hZ : p.2 ∈ transitionAnnuli c.parameters
  swap
  · exact hA ((htru D).2.1 p hpd hZ)
  rcases hcase with hdeep | ⟨-, han⟩
  swap
  · exact hA (isHolomorphicWithSignAt_one_of_analyticAt han ((hPO.tubesAreOpenCharts D).2.2.2 p hpd))
  have hlb : ∀ j, ∀ᶠ q in 𝓝 p, c.neighbourDepth D j q.2 < 2 * errorZoneDepth L := by
    intro j
    have hc' : ContinuousAt (c.neighbourDepth D j) p.2 :=
      (((hD D).1 c.initialDepth hs1 p.2 hp.2.1 hp.2.2.1).2 j).self_of_nhds.continuousAt
    have h0 : c.neighbourDepth D j p.2 = 0 := smoothRamp_eq_zero_of_le (by have := (htru D).2.2 p.2 hZ j; linarith)
    have : ∀ᶠ w in 𝓝 p.2, c.neighbourDepth D j w < 2 * errorZoneDepth L := hc'.eventually (gt_mem_nhds (by rw [h0]; linarith))
    exact (continuous_snd.tendsto p).eventually this
  apply carriesFrameFunctionAt_tubeChart_of_gluedStructureMap_eq c L D p
  filter_upwards [hnDeep, hnReg, hrawc.eventually (lt_mem_nhds hdeep), Filter.eventually_all.2 hlb]
    with q hq hqR hqr hqlb
  have hxC : realFourSpaceToComplexPair (complexPairToRealFourSpace (tubeChart c.parameters D q)) = tubeChart c.parameters D q := realFourSpaceToComplexPair_complexPairToRealFourSpace _
  have hqd := hdd D q hq
  have htv : tubeChartInv c.parameters D (realFourSpaceToComplexPair (complexPairToRealFourSpace (tubeChart c.parameters D q))) = q := by
    rw [hxC]; exact tubeChartInv_tubeChart (hPO.tubesAreOpenCharts D).2.2.1 hqd
  obtain ⟨hlD, hlnb, hlo⟩ := (hlam D).2.1 q hq
  have h1 : c.modelBlendWeight L D (complexPairToRealFourSpace (tubeChart c.parameters D q)) = 1 := by
    simp only [ConstantChoice.modelBlendWeight]
    rw [hxC, hlD]
    apply smoothStep_eq_one_of_one_le
    rw [le_sub_iff_add_le, le_div_iff₀ hb0]
    linarith
  have h0 : ∀ E, E ≠ D → c.modelBlendWeight L E (complexPairToRealFourSpace (tubeChart c.parameters D q)) = 0 := by
    intro E hE
    simp only [ConstantChoice.modelBlendWeight]
    rw [hxC]
    apply smoothStep_eq_zero_of_nonpos
    have : c.depth E (tubeChart c.parameters D q) < 2 * errorZoneDepth L := by
      by_cases hnb : ∃ j, E = neighborFace D j
      · obtain ⟨j, rfl⟩ := hnb
        rw [hlnb j]
        exact hqlb j
      · push Not at hnb
        rw [hlo E hE hnb]
        linarith
    rw [sub_nonpos, div_le_iff₀ hb0]
    linarith
  obtain ⟨hth, hHC, hfC⟩ := gluedStructure_eq_tube_of_modelBlendWeight_eq_one c L _ D h1 h0
  rw [htv] at hfC
  have hdT : tubeChartFDeriv c.parameters D (complexPairToRealFourSpace (tubeChart c.parameters D q)) = fderiv ℝ (realMapOfComplexPairMap (tubeChart c.parameters D)) (complexPairToRealFourSpace q) := by
    simp only [tubeChartFDeriv, htv]
  obtain ⟨-, hHpos, hthi, -⟩ := hG _ hqR
  refine ⟨(hPO.tubesAreOpenCharts D).2.2.2 q hqd, hpotTube (scaleParameter c L) D ht0 q hq (hRR hqR), by rw [hth, hdT], hthi, ?_,
    hHpos, hfC⟩
  rw [hHC]
  simp only [ConstantChoice.tubeMetricOperator, hdT, htv]

instance instFactDeepTubeCarriesModelFrame
    [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] [Fact HolomorphicMapCalculus] [Fact ComplexSecondDerivCalculus] [Fact CarriesFrameFunctionProperties]
    [Fact FrameOfMetricCalculus] [Fact InverseSqrtProperties] [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact TubeChartProperties] [Fact PotentialsSmooth]
    [Fact PullbackPotentialEqTubeModel] [Fact GluedFrameSmoothOnPotentialDomain] [Fact GluedStructureEqOffErrorZone] : Fact DeepTubeCarriesModelFrame := ⟨deepTubeCarriesModelFrame⟩

end MonopoleEquations.BubbleGluing
