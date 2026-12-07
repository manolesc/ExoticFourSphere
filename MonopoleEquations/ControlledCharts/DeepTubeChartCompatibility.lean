import MonopoleEquations.ControlledCharts.ControlledChartEstimates
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CornerChartEstimates
open MonopoleEquations MonopoleEquations.BubbleGluing

section
variable [Fact OrthogonalComplexStructureFacts]

lemma realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ComplexTwoSpace) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  obtain ⟨L, h1, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have := L.symm_apply_apply z
  rw [h1, h2] at this
  exact this

lemma complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  obtain ⟨L, h1, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  have := L.apply_symm_apply x
  rw [h1, h2] at this
  exact this

lemma continuous_realFourSpaceToComplexPair : Continuous realFourSpaceToComplexPair := by
  obtain ⟨L, -, h2⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
  rw [← h2]; exact L.symm.continuous

lemma tendsto_realFourSpaceToComplexPair (z : ComplexTwoSpace) : Tendsto realFourSpaceToComplexPair (𝓝 (complexPairToRealFourSpace z)) (𝓝 z) := by
  have := continuous_realFourSpaceToComplexPair.tendsto (complexPairToRealFourSpace z)
  rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace] at this
end

lemma smoothStep_of_nonpos {x : ℝ} (h : x ≤ 0) : smoothStep x = 0 := Real.smoothTransition.zero_of_nonpos h
lemma smoothStep_of_one_le {x : ℝ} (h : 1 ≤ x) : smoothStep x = 1 := Real.smoothTransition.one_of_one_le h

lemma isSmoothNear_apply_pair_of_isSmoothNear {F : ℝ × ComplexTwoSpace → ℝ} {t : ℝ} {u : ComplexTwoSpace} (h : IsSmoothNear F (t, u)) : IsSmoothNear (fun v => F (t, v)) u := by
  have hc : Continuous (fun v : ComplexTwoSpace => (t, v)) := continuous_const.prodMk continuous_id
  filter_upwards [(hc.tendsto u).eventually h] with v hv
  exact hv.comp v (contDiffAt_const.prodMk contDiffAt_id)

lemma continuousAt_tubeLogWeight (a : ℝ) (D : TubeFace) (q : ComplexTwoSpace) (h1 : q.1 ≠ 0) (hg : ContinuousAt (rampedDepthCorrection a D) q.2) :
    ContinuousAt (tubeLogWeight a D) q := by
  show ContinuousAt (fun p : ComplexTwoSpace => faceMultiplicity D * (-Real.log ‖p.1‖ + rampedDepthCorrection a D p.2)) q
  apply ContinuousAt.mul continuousAt_const
  apply ContinuousAt.add
  · exact (ContinuousAt.log (f := fun p : ComplexTwoSpace => ‖p.1‖) (by fun_prop) (norm_ne_zero_iff.2 h1)).neg
  · exact hg.comp continuousAt_snd

lemma potentialLogVolume_congr {u u' : RealFourSpace → ℝ} {x : RealFourSpace} [Fact ComplexSecondDerivCalculus] (h : u =ᶠ[𝓝 x] u') : potentialLogVolume u x = potentialLogVolume u' x := by
  have h1 : complexSecondDeriv u x = complexSecondDeriv u' x := ((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_congr_eventuallyEq h).eq_of_nhds
  unfold potentialLogVolume potentialFrame Frame.volumeDensity
  beta_reduce
  rw [h1, h.eq_of_nhds]

lemma adjointConj_inverse_adjointConj (A H : RealFourSpace →L[ℝ] RealFourSpace) (hA : A.IsInvertible) : adjointConj A.inverse (adjointConj A H) = H := by
  unfold adjointConj
  have : ContinuousLinearMap.adjoint A.inverse ∘L ContinuousLinearMap.adjoint A = 1 := by
    rw [← ContinuousLinearMap.adjoint_comp, hA.self_comp_inverse]
    exact ContinuousLinearMap.adjoint_id
  calc _ = (ContinuousLinearMap.adjoint A.inverse ∘L ContinuousLinearMap.adjoint A) ∘L H ∘L
        (A ∘L A.inverse) := by ext; simp
    _ = H := by rw [this, hA.self_comp_inverse]; ext; simp

lemma det_ne_zero_of_isInvertible (A : RealFourSpace →L[ℝ] RealFourSpace) (h : A.IsInvertible) : A.det ≠ 0 := by
  obtain ⟨e, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero

structure DeepTubePointCompatibility (c : ConstantChoice) (L : ℝ) (D : TubeFace) (u : ComplexTwoSpace) : Prop where
  complexLinearPart_comp_inverse_eq_one : complexLinearPart (tubeChartFDeriv c.parameters D (complexPairToRealFourSpace u)) ∘L (tubeChartFDeriv c.parameters D (complexPairToRealFourSpace u)).inverse = 1
  tubeMetricOperator_eq_complexSecondDeriv : c.tubeMetricOperator L D (complexPairToRealFourSpace u) = complexSecondDeriv (c.potentialOnRealFourSpace L) (complexPairToRealFourSpace u)
  potentialLogVolume_eq_of_mem_posDef : complexSecondDeriv (c.potentialOnRealFourSpace L) (complexPairToRealFourSpace u) ∈ posDefComplexLinearOperators →
    potentialLogVolume (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace (tubeChartInv c.parameters D (realFourSpaceToComplexPair (complexPairToRealFourSpace u)))) = potentialLogVolume (c.potentialOnRealFourSpace L) (complexPairToRealFourSpace u)

structure AdmissibleConstants (c : ConstantChoice) : Prop where
  one_le_initialDepth : 1 ≤ c.initialDepth
  one_le_lengthOffset : 1 ≤ c.lengthOffset
  tubeAtlas : TubeAtlas c.parameters
  tube_spec : ∀ D : TubeFace,
    (∀ a, 1 ≤ a → ∀ w : ℂ, w ≠ 0 → w ≠ 1 → IsSmoothNear (rampedDepthCorrection a D) w ∧ ∀ j, IsSmoothNear (fun w => smoothRamp a (endDepth D j w)) w) ∧
    (∀ p : ComplexTwoSpace, p.1 ≠ 0 → p.2 ≠ 0 → p.2 ≠ 1 → c.initialDepth - 1 ≤ tubeLogWeight (depthThreshold c.parameters) D p →
      p ∈ tubeDomain c.parameters D ∧ relativeNormalSize c.parameters D p ≤ tubeRadius c.parameters / 2) ∧
    (∀ p : ComplexTwoSpace, tubeLogWeight (depthThreshold c.parameters) D p ≤ tubeLogWeight c.initialDepth D p) ∧ IsOpen (c.deepLocus D) ∧
    (∀ w : ℂ, ∀ j j', j ≠ j' → depthThreshold c.parameters ≤ endDepth D j w → endDepth D j' w ≤ 2) ∧
    ∀ g : ComplexTwoSpace → ℝ, ∀ p ∈ tubeDomain c.parameters D, extendByZero c.parameters D g (tubeChart c.parameters D p) = g p
  depth_spec : ∀ D : TubeFace,
    (∀ u ∈ genericLocus, IsSmoothNear (c.depth D) u ∧ 0 ≤ c.depth D u ∧ (2 * c.initialDepth + 3 ≤ c.depth D u → ∃ p ∈ c.deepLocus D, tubeChart c.parameters D p = u) ∧
      (c.depth D u ≠ 0 → ∃ p ∈ tubeDomain c.parameters D, tubeChart c.parameters D p = u ∧ c.initialDepth < tubeLogWeight (depthThreshold c.parameters) D p)) ∧
    (∀ p ∈ c.deepLocus D, c.depth D (tubeChart c.parameters D p) = tubeLogWeight c.initialDepth D p ∧
      (∀ j, c.depth (neighborFace D j) (tubeChart c.parameters D p) = c.neighbourDepth D j p.2) ∧
      ∀ E, E ≠ D → (∀ j, E ≠ neighborFace D j) → c.depth E (tubeChart c.parameters D p) = 0) ∧
    ∀ S : ℝ, IsCompact {u ∈ genericLocus | ∀ D, c.depth D u ≤ S}
  pullbackPotential_eq_on_deepLocus : ∀ (t : ℝ) D, ∀ p ∈ c.deepLocus D,
    (c.terminalDepth + 1 ≤ tubeLogWeight c.initialDepth D p ∨ ∀ j, c.neighbourDepth D j p.2 ≤ c.terminalDepth) →
    volumeFormPullback (c.potential t) (tubeChart c.parameters D) p = c.tubeModelPotential t D p + (1 - smoothStep (tubeLogWeight c.initialDepth D p - c.terminalDepth)) * tubeLogDensityRatio c.parameters D p
  isOpen_potentialDomain_and_smooth : ∀ t : ℝ, 0 ≤ t → IsOpen (c.potentialDomain t) ∧ IsOpen (c.enlargedRegion t) ∧ c.potentialDomain t ⊆ c.enlargedRegion t ∧
    ∀ u ∈ c.enlargedRegion t, IsSmoothNear (fun z : ℝ × ComplexTwoSpace => c.potential z.1 z.2) (t, u)

theorem eventually_admissibleConstants [Fact DepthFunctionProperties] [Fact TubeDepthProperties] [Fact PullbackPotentialEqTubeModel] [Fact PotentialsSmooth] : ∀ᶠ c in constantChoiceFilter, AdmissibleConstants c := by
  have h1 : ∀ᶠ c in constantChoiceFilter, 1 ≤ c.initialDepth := by
    rw [eventually_constantChoiceFilter_iff]
    refine Eventually.of_forall fun k => ?_
    filter_upwards [eventually_ge_atTop 1] with s1 hs1
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => Eventually.of_forall fun _ => hs1
  filter_upwards [h1, (Fact.out : DepthFunctionProperties), (Fact.out : TubeDepthProperties), (Fact.out : PullbackPotentialEqTubeModel),
    (Fact.out : PotentialsSmooth)] with c hs1 hdb hla hmi hps
  exact ⟨hs1, hdb.2.2.1, hdb.1, hdb.2.2.2.2.2.2.2.2.2, hla, hmi, hps.2.1⟩

section
variable [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus]

theorem tubeChartInv_eq_of_tubeChart_eq (c : ConstantChoice) (hc : AdmissibleConstants c) (D : TubeFace) (u q : ComplexTwoSpace) (hq : q ∈ tubeDomain c.parameters D) (hqu : tubeChart c.parameters D q = u) :
    tubeChartInv c.parameters D u = q := by
  have h : ∃ p ∈ tubeDomain c.parameters D, tubeChart c.parameters D p = u := ⟨q, hq, hqu⟩
  unfold tubeChartInv
  rw [dif_pos h]
  exact (hc.tubeAtlas.tubesAreOpenCharts D).2.2.1 h.choose_spec.1 hq (h.choose_spec.2.trans hqu.symm)

theorem deepTubePointCompatibility_of_analyticAt_tubeChart (c : ConstantChoice) (hc : AdmissibleConstants c) (L : ℝ) (hL : c.terminalDepth + 2 ≤ 2 * errorZoneDepth L) (hL' : 2 * c.initialDepth + 3 ≤ 2 * errorZoneDepth L)
    (ht : 0 ≤ scaleParameter c L) (u : ComplexTwoSpace) (hu : u ∈ c.enlargedRegion (scaleParameter c L)) (D : TubeFace) (hlam : 2 * errorZoneDepth L < c.depth D u)
    (han : AnalyticAt ℂ (tubeChart c.parameters D) (tubeChartInv c.parameters D u)) : DeepTubePointCompatibility c L D u := by
  obtain ⟨hla1, hla2, -⟩ := hc.depth_spec D
  have huM : u ∈ genericLocus := hu.1
  obtain ⟨-, -, hdeep, -⟩ := hla1 u huM
  obtain ⟨q, hqD, hqu⟩ := hdeep (by linarith)
  obtain ⟨hgam, hdom, -, hopen, -, -⟩ := hc.tube_spec D
  have hqdom : q ∈ tubeDomain c.parameters D := (hdom q hqD.1 hqD.2.1 hqD.2.2.1 (by linarith [hqD.2.2.2])).1
  have htq : tubeChartInv c.parameters D u = q := tubeChartInv_eq_of_tubeChart_eq c hc D u q hqdom hqu
  rw [htq] at han
  have hloc : IsSmoothLocalDiffeomorphAt (tubeChart c.parameters D) q := (hc.tubeAtlas.tubesAreOpenCharts D).2.2.2 q hqdom
  obtain ⟨-, -, hinv⟩ := (Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothNear_of_isSmoothLocalDiffeomorphAt _ q hloc
  have hjac : complexDerivDet (tubeChart c.parameters D) q ≠ 0 := by
    have han' : AnalyticAt ℂ (tubeChart c.parameters D) (realFourSpaceToComplexPair (complexPairToRealFourSpace q)) := by rwa [realFourSpaceToComplexPair_complexPairToRealFourSpace]
    have := ((Fact.out : HolomorphicMapCalculus).smooth_complexLinear_realMap_of_analyticAt han').2.2.2.1
    rw [realFourSpaceToComplexPair_complexPairToRealFourSpace] at this
    intro h0; rw [h0] at this; simp at this; exact det_ne_zero_of_isInvertible _ hinv this
  have hhol : IsHolomorphicWithSignAt (tubeChart c.parameters D) 1 q := Or.inl ⟨rfl, han, hjac⟩
  obtain ⟨-, -, -, hBc⟩ := (Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt _ 1 q hhol
  have hBc' := (hBc rfl).2
  have hdT : tubeChartFDeriv c.parameters D (complexPairToRealFourSpace u) = fderiv ℝ (realMapOfComplexPairMap (tubeChart c.parameters D)) (complexPairToRealFourSpace q) := by
    unfold tubeChartFDeriv; rw [realFourSpaceToComplexPair_complexPairToRealFourSpace, htq]
  have hsmu : IsSmoothNear (c.potential (scaleParameter c L)) (tubeChart c.parameters D q) := by
    rw [hqu]; exact isSmoothNear_apply_pair_of_isSmoothNear ((hc.isOpen_potentialDomain_and_smooth _ ht).2.2.2 u hu)
  obtain ⟨-, hlev, -, -, hpotF⟩ := (Fact.out : LogAbsDetFDerivPullbackProperties).complexSecondDeriv_pullbackPotential (c.potential (scaleParameter c L)) (tubeChart c.parameters D) 1 q hhol hsmu
  have hev : c.tubeModelPotential (scaleParameter c L) D =ᶠ[𝓝 q] volumeFormPullback (c.potential (scaleParameter c L)) (tubeChart c.parameters D) := by
    have hraw : tubeLogWeight c.initialDepth D q = c.depth D u := by rw [← hqu]; exact (hla2 q hqD).1.symm
    have hcont : ContinuousAt (tubeLogWeight c.initialDepth D) q :=
      continuousAt_tubeLogWeight _ _ _ hqD.1 ((hgam c.initialDepth hc.one_le_initialDepth q.2 hqD.2.1 hqD.2.2.1).1.self_of_nhds.continuousAt)
    have h1 : ∀ᶠ p in 𝓝 q, c.terminalDepth + 1 < tubeLogWeight c.initialDepth D p :=
      hcont.eventually (lt_mem_nhds (by linarith))
    filter_upwards [h1, hopen.mem_nhds hqD] with p hp hpD
    rw [hc.pullbackPotential_eq_on_deepLocus _ D p hpD (Or.inl hp.le), smoothStep_of_one_le (by linarith), sub_self, zero_mul, add_zero]
  have hev' : c.tubeModelPotentialOnRealFourSpace L D =ᶠ[𝓝 (complexPairToRealFourSpace q)] volumeFormPullback (c.potential (scaleParameter c L)) (tubeChart c.parameters D) ∘ realFourSpaceToComplexPair :=
    (tendsto_realFourSpaceToComplexPair q).eventually hev
  have hlevq : complexSecondDeriv (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace q) = complexSecondDeriv (volumeFormPullback (c.potential (scaleParameter c L)) (tubeChart c.parameters D) ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace q) :=
    ((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_congr_eventuallyEq hev').eq_of_nhds
  refine ⟨?_, ?_, ?_⟩
  · rw [hdT, hBc', hinv.self_comp_inverse]; rfl
  · unfold ConstantChoice.tubeMetricOperator
    rw [hdT, hBc', realFourSpaceToComplexPair_complexPairToRealFourSpace, htq, hlevq, hlev, hqu]
    exact adjointConj_inverse_adjointConj _ _ hinv
  · intro hpos
    rw [realFourSpaceToComplexPair_complexPairToRealFourSpace, htq, potentialLogVolume_congr hev', hpotF (by rw [hqu]; exact hpos), hqu]; rfl

end

end MonopoleEquations.CornerChartEstimates

namespace MonopoleEquations.BubbleGluing
open MonopoleEquations.CornerChartEstimates

theorem gluedStructureEqOffErrorZone_holds [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus] [Fact HolomorphicMapCalculus] [Fact DepthFunctionProperties] [Fact TubeDepthProperties]
    [Fact PullbackPotentialEqTubeModel] [Fact PotentialsSmooth] : GluedStructureEqOffErrorZone := by
  filter_upwards [eventually_admissibleConstants] with c hc
  have hb : Tendsto errorZoneDepth atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop 0, hb.eventually (eventually_ge_atTop ((c.terminalDepth + 2) / 2)),
    hb.eventually (eventually_ge_atTop ((2 * c.initialDepth + 3) / 2))] with L hL0 hL1 hL2
  intro u hu hhol
  have hb0 : 0 < errorZoneDepth L := Real.rpow_pos_of_pos hL0 _
  have ht : 0 ≤ scaleParameter c L := by
    unfold scaleParameter; apply inv_nonneg.2; linarith [hc.one_le_lengthOffset]
  have key : ∀ D, c.modelBlendWeight L D (complexPairToRealFourSpace u) = 0 ∨ DeepTubePointCompatibility c L D u := by
    intro D
    by_cases h : 2 * errorZoneDepth L < c.depth D u
    · exact Or.inr (deepTubePointCompatibility_of_analyticAt_tubeChart c hc L (by linarith) (by linarith) ht u hu D h (hhol D h))
    · left; unfold ConstantChoice.modelBlendWeight; rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; apply smoothStep_of_nonpos
      push Not at h
      rw [sub_nonpos, div_le_iff₀ hb0]; linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold ConstantChoice.gluedStructureMap
    rw [Finset.sum_eq_zero, add_zero]
    intro D _
    rcases key D with h | h
    · rw [h, zero_smul]
    · rw [h.complexLinearPart_comp_inverse_eq_one, sub_self, smul_zero]
  · unfold ConstantChoice.gluedMetricOperator
    rw [Finset.sum_eq_zero, add_zero]
    intro D _
    rcases key D with h | h
    · rw [h, zero_smul]
    · rw [h.tubeMetricOperator_eq_complexSecondDeriv, sub_self, smul_zero]
  · intro hpos
    unfold ConstantChoice.gluedLogVolume
    rw [Finset.sum_eq_zero, add_zero]
    intro D _
    rcases key D with h | h
    · rw [h, zero_mul]
    · rw [h.potentialLogVolume_eq_of_mem_posDef hpos, sub_self, mul_zero]

end MonopoleEquations.BubbleGluing
