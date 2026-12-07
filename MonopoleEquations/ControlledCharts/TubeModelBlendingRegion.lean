import MonopoleEquations.ControlledCharts.TubeModelFrameChange
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeModelGluing
open BubbleGluing

theorem tubeChartInv_tubeChart {k : Parameters} {D : TubeFace} {p : ComplexTwoSpace} (hinj : InjOn (tubeChart k D) (tubeDomain k D)) (hp : p ∈ tubeDomain k D) :
    tubeChartInv k D (tubeChart k D p) = p := by
  have h : ∃ p' ∈ tubeDomain k D, tubeChart k D p' = tubeChart k D p := ⟨p, hp, rfl⟩
  rw [tubeChartInv, dif_pos h]
  exact hinj h.choose_spec.1 hp h.choose_spec.2

theorem isSmoothNear_apply_of_uncurry {F : ℝ → ComplexTwoSpace → ℝ} {t : ℝ} {u : ComplexTwoSpace} (h : IsSmoothNear (fun z : ℝ × ComplexTwoSpace => F z.1 z.2) (t, u)) :
    IsSmoothNear (F t) u := by
  have hc : Continuous (fun v : ComplexTwoSpace => (t, v)) := continuous_const.prodMk continuous_id
  have := (hc.tendsto u).eventually h
  exact this.mono fun v hv => hv.comp v ((contDiff_const.prodMk contDiff_id).contDiffAt)

theorem smoothStep_eq_one_of_one_le {x : ℝ} (h : 1 ≤ x) : smoothStep x = 1 := Real.smoothTransition.one_of_one_le h
theorem smoothStep_eq_zero_of_nonpos {x : ℝ} (h : x ≤ 0) : smoothStep x = 0 := Real.smoothTransition.zero_of_nonpos h

theorem smoothRamp_eq_zero_of_le {a b : ℝ} (h : b ≤ a) : smoothRamp a b = 0 := by
  rw [smoothRamp, smoothStep_eq_zero_of_nonpos (by linarith), mul_zero]

theorem continuousAt_tubeLogWeight {a : ℝ} {D : TubeFace} {p : ComplexTwoSpace} (hp1 : p.1 ≠ 0) (hg : IsSmoothNear (rampedDepthCorrection a D) p.2) :
    ContinuousAt (tubeLogWeight a D) p := by
  have h0 : ContinuousAt (fun q : ComplexTwoSpace => ‖q.1‖) p := (continuous_norm.comp continuous_fst).continuousAt
  have h1 : ContinuousAt (fun q : ComplexTwoSpace => logNorm q.1) p :=
    ContinuousAt.comp (f := fun q : ComplexTwoSpace => ‖q.1‖) (x := p) (Real.continuousAt_log (norm_ne_zero_iff.2 hp1)) h0
  have h2 : ContinuousAt (fun q : ComplexTwoSpace => rampedDepthCorrection a D q.2) p :=
    hg.self_of_nhds.continuousAt.comp continuous_snd.continuousAt
  exact continuousAt_const.mul (h1.neg.add h2)

theorem gluedStructure_eq_tube_of_modelBlendWeight_eq_one (c : ConstantChoice) (L : ℝ) (x : RealFourSpace) (D : TubeFace) (h1 : c.modelBlendWeight L D x = 1)
    (h0 : ∀ E, E ≠ D → c.modelBlendWeight L E x = 0) :
    c.gluedStructureMap L x = complexLinearPart (tubeChartFDeriv c.parameters D x) ∘L (tubeChartFDeriv c.parameters D x).inverse ∧ c.gluedMetricOperator L x = c.tubeMetricOperator L D x ∧
      c.gluedLogVolume L x = potentialLogVolume (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace (tubeChartInv c.parameters D (realFourSpaceToComplexPair x))) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [ConstantChoice.gluedStructureMap]
    rw [Finset.sum_eq_single D (fun E _ hE => by rw [h0 E hE, zero_smul]) (by simp), h1, one_smul]
    abel
  · simp only [ConstantChoice.gluedMetricOperator]
    rw [Finset.sum_eq_single D (fun E _ hE => by rw [h0 E hE, zero_smul]) (by simp), h1, one_smul]
    abel
  · simp only [ConstantChoice.gluedLogVolume]
    rw [Finset.sum_eq_single D (fun E _ hE => by rw [h0 E hE, zero_mul]) (by simp), h1, one_mul]
    ring

variable [Fact OrthogonalComplexStructureFacts] [Fact LogAbsDetFDerivPullbackProperties] [Fact ComplexSecondDerivCalculus]

theorem carriesFrameFunctionAt_tubeChart_of_eq_pullback [Fact CarriesFrameFunctionProperties] (c : ConstantChoice) (L : ℝ) (D : TubeFace) (p : ComplexTwoSpace)
    (hhol : IsHolomorphicWithSignAt (tubeChart c.parameters D) 1 p) (hsm : IsSmoothNear (c.potential (scaleParameter c L)) (tubeChart c.parameters D p))
    (heq : c.tubeModelPotential (scaleParameter c L) D =ᶠ[𝓝 p] volumeFormPullback (c.potential (scaleParameter c L)) (tubeChart c.parameters D))
    (hpos : complexSecondDeriv (c.potentialOnRealFourSpace L) (complexPairToRealFourSpace (tubeChart c.parameters D p)) ∈ posDefComplexLinearOperators)
    (hoff : ∀ᶠ q in 𝓝 p, c.gluedFrame L (complexPairToRealFourSpace (tubeChart c.parameters D q)) = potentialFrame (c.potentialOnRealFourSpace L) (complexPairToRealFourSpace (tubeChart c.parameters D q)) ∧
      c.gluedLogVolume L (complexPairToRealFourSpace (tubeChart c.parameters D q)) = potentialLogVolume (c.potentialOnRealFourSpace L) (complexPairToRealFourSpace (tubeChart c.parameters D q))) :
    complexSecondDeriv (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace p) ∈ posDefComplexLinearOperators ∧ CarriesFrameFunctionAt (potentialFrame (c.tubeModelPotentialOnRealFourSpace L D)) (c.gluedFrame L) (potentialLogVolume (c.tubeModelPotentialOnRealFourSpace L D)) (c.gluedLogVolume L)
      (realMapOfComplexPairMap (tubeChart c.parameters D)) 1 (complexPairToRealFourSpace p) := by
  have hcar := (Fact.out : CarriesFrameFunctionProperties).potentialFrame_of_holomorphic_pullback (c.tubeModelPotential (scaleParameter c L) D) (c.potential (scaleParameter c L)) (tubeChart c.parameters D) 1 p hhol hsm heq hpos
  refine ⟨?_, carriesFrameFunctionAt_congr_target hcar ?_⟩
  · have hlp := (Fact.out : LogAbsDetFDerivPullbackProperties).complexSecondDeriv_pullbackPotential (c.potential (scaleParameter c L)) (tubeChart c.parameters D) 1 p hhol hsm
    have heq' : c.tubeModelPotentialOnRealFourSpace L D =ᶠ[𝓝 (complexPairToRealFourSpace p)] volumeFormPullback (c.potential (scaleParameter c L)) (tubeChart c.parameters D) ∘ realFourSpaceToComplexPair := eventually_comp_realFourSpaceToComplexPair heq
    rw [((Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_congr_eventuallyEq heq').self_of_nhds]
    exact hlp.2.2.2.1.2 hpos
  · filter_upwards [eventually_comp_realFourSpaceToComplexPair hoff] with y hy
    exact hy

theorem carriesFrameFunctionAt_tubeChart_of_gluedStructureMap_eq [Fact FrameOfMetricCalculus] [Fact InverseSqrtProperties] (c : ConstantChoice) (L : ℝ) (D : TubeFace) (p : ComplexTwoSpace)
    (hloc : ∀ᶠ q in 𝓝 p, IsSmoothLocalDiffeomorphAt (tubeChart c.parameters D) q ∧ IsSmoothNear (c.tubeModelPotential (scaleParameter c L) D) q ∧
      c.gluedStructureMap L (complexPairToRealFourSpace (tubeChart c.parameters D q)) = complexLinearPart (fderiv ℝ (realMapOfComplexPairMap (tubeChart c.parameters D)) (complexPairToRealFourSpace q)) ∘L
        (fderiv ℝ (realMapOfComplexPairMap (tubeChart c.parameters D)) (complexPairToRealFourSpace q)).inverse ∧
      (c.gluedStructureMap L (complexPairToRealFourSpace (tubeChart c.parameters D q))).IsInvertible ∧
      c.gluedMetricOperator L (complexPairToRealFourSpace (tubeChart c.parameters D q)) = adjointConj (complexLinearPart (fderiv ℝ (realMapOfComplexPairMap (tubeChart c.parameters D)) (complexPairToRealFourSpace q))).inverse
        (complexSecondDeriv (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace q)) ∧
      c.gluedMetricOperator L (complexPairToRealFourSpace (tubeChart c.parameters D q)) ∈ posDefComplexLinearOperators ∧
      c.gluedLogVolume L (complexPairToRealFourSpace (tubeChart c.parameters D q)) = potentialLogVolume (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace q)) :
    complexSecondDeriv (c.tubeModelPotentialOnRealFourSpace L D) (complexPairToRealFourSpace p) ∈ posDefComplexLinearOperators ∧ CarriesFrameFunctionAt (potentialFrame (c.tubeModelPotentialOnRealFourSpace L D)) (c.gluedFrame L) (potentialLogVolume (c.tubeModelPotentialOnRealFourSpace L D)) (c.gluedLogVolume L)
      (realMapOfComplexPairMap (tubeChart c.parameters D)) 1 (complexPairToRealFourSpace p) := by
  have hy : ∀ᶠ y in 𝓝 (complexPairToRealFourSpace p), complexSecondDeriv (c.tubeModelPotentialOnRealFourSpace L D) y ∈ posDefComplexLinearOperators ∧
      IsOrientedOrthogonalNormalizingIf (frameChangeDerivative (potentialFrame (c.tubeModelPotentialOnRealFourSpace L D)) (c.gluedFrame L) (realMapOfComplexPairMap (tubeChart c.parameters D)) y) True ∧
      complexStructureSign (frameChangeDerivative (potentialFrame (c.tubeModelPotentialOnRealFourSpace L D)) (c.gluedFrame L) (realMapOfComplexPairMap (tubeChart c.parameters D)) y) = 1 ∧
      potentialLogVolume (c.tubeModelPotentialOnRealFourSpace L D) y = c.gluedLogVolume L (realMapOfComplexPairMap (tubeChart c.parameters D) y) := by
    filter_upwards [eventually_comp_realFourSpaceToComplexPair hloc] with y ⟨hl, hs, hth, hthi, hH, hHp, hf⟩
    rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at hth hH hf
    have hsm := (Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothNear_of_isSmoothLocalDiffeomorphAt _ _ hl
    rw [complexPairToRealFourSpace_realFourSpaceToComplexPair] at hsm
    have hsu : IsSmoothNear (c.tubeModelPotentialOnRealFourSpace L D) y := isSmoothNear_comp_realFourSpaceToComplexPair hs
    have hherm := (Fact.out : ComplexSecondDerivCalculus).complexSecondDeriv_selfAdjoint_complexLinear hsu
    have := frameChangeDerivative_frameOfMetric_of_adjointConj_mem (u := c.tubeModelPotentialOnRealFourSpace L D) (θ' := c.gluedStructureMap L) (H' := c.gluedMetricOperator L) (φ := realMapOfComplexPairMap (tubeChart c.parameters D)) (y := y)
      hsm.2.2 hth hthi hH hHp hherm.1 hherm.2
    exact ⟨this.1, this.2.1, this.2.2, hf.symm⟩
  refine ⟨hy.self_of_nhds.1, ?_, ?_⟩
  · have := ((Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothNear_of_isSmoothLocalDiffeomorphAt _ _ hloc.self_of_nhds.1).2.1
    exact this
  · filter_upwards [hy] with y h
    exact h.2

end MonopoleEquations.TubeModelGluing
