import MonopoleEquations.NeckMetricEstimates.HorizontalDeckPotential
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
open BubbleGluing PotentialFrameSmoothness

theorem frameCarriedToHorizontalPosTube_of_specs [Fact CoframeComplexSecondDerivCalculus] [Fact CoframeSpec] [Fact StandingHypothesesConsequences] [Fact ProfileJetBounds] [Fact CovariantUnderBaseDataChange]
    [Fact FibreDataCarrySpec] : FrameCarriedToHorizontalPosTube := by
  intro K D CB c hH hAL p j x hx hz hah
  have hN : K.NumericalHypotheses := hH.1
  have hbase : BaseGeometry K.constants K.gluing D K.baseData CB := hH.2.2.2.2.2.2.2
  obtain ⟨hA1, hκ, hκ1, -, hLκ⟩ := id hN
  have hL : 0 < K.gluing.depth := by
    by_contra hneg
    rw [Real.sqrt_eq_zero'.2 (not_lt.1 hneg)] at hLκ; linarith
  set z := (realFourSpaceToComplexPair x).2 with hzdef
  have hPt : K.IsRegularPoint p 0 x := (hAL.2 p 0 x hx).1
  have hLow : K.IsUniformlyPositive p 0 x c := (hAL.2 p 0 x hx).2
  obtain ⟨ph, hph, hexp, hcar⟩ := hbase.exists_local_log_of_mem_deckBase j z hz
  set D' : HolomorphicFibreData := ⟨fun y => Complex.exp (y - j * K.gluing.depth),
    fun y => K.constants.basePotential (scaleParameter K.constants K.gluing.depth) .horizontalDeck (Complex.exp (y - j * K.gluing.depth)), fderiv ℝ ph⟩ with hD'
  have hcar' : CarriesHolomorphicallyAt (K.baseData.baseData 0) D' id z := hcar
  have HA := (Fact.out : StandingHypothesesConsequences) K D CB hH
  have hzB : z ∈ K.gluing.cuspComplement := hx.1
  have hreg0 : IsRegularFibreDataAt (K.baseData.baseData 0) z := (HA.1 z hzB).2.2.2.1 0
  have BC : FibreDataCarrySpec := Fact.out
  have hreg' := BC.2.2.2.1 (K.baseData.baseData 0) D' z hreg0 hcar'
  set K' : BubblingData := K.withBaseData D' K.baseData.depth with hK'
  have hPt' : K'.IsRegularPoint p 0 x := ⟨hreg'.1, hPt.2.1, hPt.2.2.1, hPt.2.2.2⟩
  have hcov := (Fact.out : CovariantUnderBaseDataChange) K (K.baseData.baseData 0) D' K.baseData.depth K.baseData.depth id p x 0 c hN hPt
    (by rw [baseMapLift_id]; exact hPt') hcar' (Eventually.of_forall fun _ => rfl)
  have hΦ : ∀ y, BubblingData.baseMapLift id y + complexPairToRealFourSpace (((0 : ℝ) : ℂ) * Complex.I, 0) = y := by
    intro y; simp only [baseMapLift_id, Complex.ofReal_zero, zero_mul, Prod.mk_zero_zero, complexPairToRealFourSpace_zero, add_zero]
  dsimp only at hcov
  simp only [hΦ] at hcov
  obtain ⟨-, hiff, hcarK⟩ := hcov
  have hLow' : K'.IsUniformlyPositive p 0 x c := hiff.1 hLow
  have hcar1 : CarriesFrameFunctionAtPoint (K.frame p 0) (K'.frame p 0) (K.logVolumeRatio p 0) (K'.logVolumeRatio p 0) id 1 x := hcarK hLow
  have TA' := (Fact.out : CoframeSpec) K' p 0 x hN hPt'
  obtain ⟨phT, hphT, hαT, hPrim⟩ := TA'.1
  have hcst := eventually_eq_add_const_of_fderiv_eq hph hphT (hαT.mono fun y hy => hy)
  set c0 := ph z - phT z with hc0
  set A' : ℂ := (K.constants.lengthOffset : ℂ) + c0 with hA'
  obtain ⟨Φc, hΦc⟩ : ∃ f : ℂ × ℂ → ℂ × ℂ, f = fun w => (Complex.exp (A' + w.1), w.2) := ⟨_, rfl⟩
  set Φ₀ : RealFourSpace → RealFourSpace := fun y => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + phT (realFourSpaceToComplexPair y).2, D'.coord (realFourSpaceToComplexPair y).2) with hΦ₀
  have hPrim' : IsCoordinatePrimitive (K'.coframe 0) Φ₀ x := hPrim
  set u' : RealFourSpace → ℝ := K.constants.tubeModelPotential (scaleParameter K.constants K.gluing.depth) .horizontalDeck ∘ realFourSpaceToComplexPair with hu'def
  set r : RealFourSpace → ℝ := fun w => 2 * (K.constants.lengthOffset + c0.re) +
    ((2 : ℝ) • (EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ)) w with hrdef
  have hrv : ∀ w, r w = 2 * (K.constants.lengthOffset + c0.re) + 2 * w 0 := fun w => rfl
  have hzt : Tendsto (fun y : RealFourSpace => (realFourSpaceToComplexPair y).2) (𝓝 x) (𝓝 z) :=
    (continuous_snd.comp contDiff_realFourSpaceToComplexPair.continuous).tendsto x
  have hB23 : ∀ᶠ y in 𝓝 x, (realFourSpaceToComplexPair y).2 ∈ K.gluing.sheetRegion j := hzt.eventually ((isOpen_sheetRegion K.gluing hL j).mem_nhds hz)
  have hahc : ∀ᶠ y in 𝓝 x, BubblingData.height y < K.kappa * K.gluing.depth := by
    have hc : Continuous (fun y : RealFourSpace => BubblingData.height y) :=
      (EuclideanSpace.proj (0 : Fin 4) : RealFourSpace →L[ℝ] ℝ).continuous.neg
    exact hc.continuousAt.eventually_lt continuousAt_const hah
  have hre : ∀ y : RealFourSpace, ((realFourSpaceToComplexPair y).2 - (j : ℂ) * (K.gluing.depth : ℂ)).re = (realFourSpaceToComplexPair y).2.re - j * K.gluing.depth := by
    intro y; simp
  have hqf : ∀ y : RealFourSpace, Complex.exp (ph (realFourSpaceToComplexPair y).2) =
      ((Real.exp (rampedDepthCorrection K.constants.initialDepth .horizontalDeck (Complex.exp ((realFourSpaceToComplexPair y).2 - j * K.gluing.depth))) : ℝ) : ℂ) *
        Complex.exp (-π * K.gluing.twists.areaTwist (K.gluing.areaCoord ((realFourSpaceToComplexPair y).2.re - j * K.gluing.depth)) * Complex.I) *
        (unitVector (cutoffOneSubAtThreePoints (Complex.exp ((realFourSpaceToComplexPair y).2 - j * K.gluing.depth))))⁻¹ →
      realFourSpaceToComplexPair (K.tubeCoordHorizontalDeck j y) = (Complex.exp (K.constants.lengthOffset + (realFourSpaceToComplexPair y).1 + ph (realFourSpaceToComplexPair y).2),
        Complex.exp ((realFourSpaceToComplexPair y).2 - j * K.gluing.depth)) := by
    intro y h1
    simp only [BubblingData.tubeCoordHorizontalDeck, realFourSpaceToComplexPair_complexPairToRealFourSpace]
    rw [hre, ← h1, ← Complex.exp_add]
  have hφ : K.tubeCoordHorizontalDeck j =ᶠ[𝓝 x] realMapOfComplexPairMap Φc ∘ Φ₀ := by
    filter_upwards [hzt.eventually hexp, hzt.eventually hcst] with y h1 h2
    rw [← complexPairToRealFourSpace_realFourSpaceToComplexPair (K.tubeCoordHorizontalDeck j y), hqf y h1]
    simp only [Function.comp_apply, realMapOfComplexPairMap, hΦ₀, realFourSpaceToComplexPair_complexPairToRealFourSpace, hΦc, h2]
    congr 3
    rw [hA']; ring
  have hu : ∀ᶠ y in 𝓝 x, K'.potential p 0 y = u' (K.tubeCoordHorizontalDeck j y) + r (Φ₀ y) := by
    filter_upwards [hzt.eventually hexp, hzt.eventually hcst, hB23, hahc] with y h1 h2 h3 h4
    have hbe : K.baseData.depth (realFourSpaceToComplexPair y).2 = 0 := (hbase.depth_eq_zero_of_mem_deckBase j _ h3).2
    have hgam : (ph (realFourSpaceToComplexPair y).2).re = rampedDepthCorrection K.constants.initialDepth .horizontalDeck (Complex.exp ((realFourSpaceToComplexPair y).2 - j * K.gluing.depth)) :=
      re_eq_of_exp_eq_real_exp_mul (by simp) h1
    have hst : smoothStep (BubblingData.height y / (K.kappa * K.gluing.depth) - 1) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one (by positivity)]; exact h4.le)
    show D'.logDensity (realFourSpaceToComplexPair y).2 + K.potentialPerturbation p (BubblingData.height y, K.baseData.depth (realFourSpaceToComplexPair y).2) = K.constants.tubeModelPotential (scaleParameter K.constants K.gluing.depth) .horizontalDeck (realFourSpaceToComplexPair (K.tubeCoordHorizontalDeck j y)) + r (Φ₀ y)
    rw [hbe, potentialPerturbation_eq_potentialPerturbation_zero K p _ _ (Or.inl hst), hqf y h1, tubeModelPotential_eq, tubeLogWeight_horizontalDeck, triangularEndDepthSum_horizontalDeck, hrv]
    have hlg : logNorm (Complex.exp (K.constants.lengthOffset + (realFourSpaceToComplexPair y).1 + ph (realFourSpaceToComplexPair y).2)) = K.constants.lengthOffset + y 0 + (ph (realFourSpaceToComplexPair y).2).re := by
      simp [logNorm, Complex.norm_exp, realFourSpaceToComplexPair_fst_re]
    have harg : K.constants.lengthOffset + (-logNorm (Complex.exp (K.constants.lengthOffset + (realFourSpaceToComplexPair y).1 + ph (realFourSpaceToComplexPair y).2)) +
        rampedDepthCorrection K.constants.initialDepth .horizontalDeck (Complex.exp ((realFourSpaceToComplexPair y).2 - j * K.gluing.depth))) = BubblingData.height y := by
      rw [hlg, ← hgam]; simp [BubblingData.height]
    rw [harg, hlg]
    have hre2 : (ph (realFourSpaceToComplexPair y).2).re = (phT (realFourSpaceToComplexPair y).2).re + c0.re := by rw [h2, Complex.add_re]
    simp only [hΦ₀, complexPairToRealFourSpace_apply_zero, Complex.add_re, realFourSpaceToComplexPair_fst_re, hD']
    linarith
  have hZ : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ D'.coord y ∧ (fderiv ℝ D'.coord y).IsInvertible :=
    (BC.1 D' z hreg'.1).mono fun y hy => ⟨hy.1.self_of_nhds, hy.2.2.1⟩
  have huB : IsSmoothNear (K.constants.basePotential (scaleParameter K.constants K.gluing.depth) .horizontalDeck) (D'.coord z) :=
    isSmoothNear_of_eventually_comp_eq (G0 := D'.logDensity) hZ hreg'.1.2.1 (Eventually.of_forall fun _ => rfl)
  have hgamS : IsSmoothNear (rampedDepthCorrection K.constants.initialDepth .horizontalDeck) (D'.coord z) :=
    isSmoothNear_of_eventually_comp_eq (G0 := fun y => (ph y).re) hZ (isSmoothNear_comp (isSmoothNear_of_contDiff Complex.reCLM.contDiff _) hph)
      (hexp.mono fun y hy => (re_eq_of_exp_eq_real_exp_mul (by simp) hy).symm)
  have hqx := hqf x hexp.self_of_nhds
  rw [← hzdef] at hqx
  have hE : (realFourSpaceToComplexPair (K.tubeCoordHorizontalDeck j x)).1 ≠ 0 := by rw [hqx]; exact Complex.exp_ne_zero _
  have hW : (realFourSpaceToComplexPair (K.tubeCoordHorizontalDeck j x)).2 = D'.coord z := by rw [hqx]
  have hlgS : IsSmoothNear (fun w : RealFourSpace => logNorm (realFourSpaceToComplexPair w).1) (K.tubeCoordHorizontalDeck j x) :=
    isSmoothNear_comp (f := logNorm) (g := fun w : RealFourSpace => (realFourSpaceToComplexPair w).1) (isSmoothNear_logNorm hE) (isSmoothNear_of_contDiff (contDiff_fst.comp contDiff_realFourSpaceToComplexPair) _)
  have huBS : IsSmoothNear (fun w : RealFourSpace => K.constants.basePotential (scaleParameter K.constants K.gluing.depth) .horizontalDeck (realFourSpaceToComplexPair w).2) (K.tubeCoordHorizontalDeck j x) :=
    isSmoothNear_comp (f := K.constants.basePotential (scaleParameter K.constants K.gluing.depth) .horizontalDeck) (g := fun w : RealFourSpace => (realFourSpaceToComplexPair w).2)
      (by show IsSmoothNear _ (realFourSpaceToComplexPair (K.tubeCoordHorizontalDeck j x)).2; rw [hW]; exact huB)
      (isSmoothNear_of_contDiff (contDiff_snd.comp contDiff_realFourSpaceToComplexPair) _)
  have hgamS' : IsSmoothNear (fun w : RealFourSpace => rampedDepthCorrection K.constants.initialDepth .horizontalDeck (realFourSpaceToComplexPair w).2) (K.tubeCoordHorizontalDeck j x) :=
    isSmoothNear_comp (f := rampedDepthCorrection K.constants.initialDepth .horizontalDeck) (g := fun w : RealFourSpace => (realFourSpaceToComplexPair w).2)
      (by show IsSmoothNear _ (realFourSpaceToComplexPair (K.tubeCoordHorizontalDeck j x)).2; rw [hW]; exact hgamS)
      (isSmoothNear_of_contDiff (contDiff_snd.comp contDiff_realFourSpaceToComplexPair) _)
  have hgam0 : (ph z).re = rampedDepthCorrection K.constants.initialDepth .horizontalDeck (Complex.exp (z - j * K.gluing.depth)) := re_eq_of_exp_eq_real_exp_mul (by simp) hexp.self_of_nhds
  have hlg0 : logNorm (realFourSpaceToComplexPair (K.tubeCoordHorizontalDeck j x)).1 = K.constants.lengthOffset + x 0 + (ph z).re := by
    rw [hqx]; simp [logNorm, Complex.norm_exp, realFourSpaceToComplexPair_fst_re]
  have hg0 : K.constants.lengthOffset + (-logNorm (realFourSpaceToComplexPair (K.tubeCoordHorizontalDeck j x)).1 + rampedDepthCorrection K.constants.initialDepth .horizontalDeck (realFourSpaceToComplexPair (K.tubeCoordHorizontalDeck j x)).2) = BubblingData.height x := by
    rw [hlg0, hqx, ← hgam0]; simp [BubblingData.height]
  have hMLpos : K.gluing.depth ≤ K.fullWidth := by unfold BubblingData.fullWidth; linarith
  have hRg0 : K.IsAdmissibleHeightDepth 0 (BubblingData.height x) 0 := by
    refine ⟨hPt.2.2.2.1, le_refl 0, by positivity, ?_⟩
    rw [widthOfDepth_zero]
    have : K.kappa * K.gluing.depth ≤ 1 / 10 ^ 6 * K.gluing.depth := mul_le_mul_of_nonneg_right hκ1 hL.le
    linarith
  have hPPs : IsSmoothNear (fun q : ℝ × ℝ × ℝ => K.potentialPerturbation q.1 q.2) (0, BubblingData.height x, 0) :=
    ((Fact.out : ProfileJetBounds).1 K hN 0 (BubblingData.height x) 0 hRg0).1
  have hgS : IsSmoothNear (fun w : RealFourSpace => ((0 : ℝ), K.constants.lengthOffset + (-logNorm (realFourSpaceToComplexPair w).1 + rampedDepthCorrection K.constants.initialDepth .horizontalDeck (realFourSpaceToComplexPair w).2), (0 : ℝ)))
      (K.tubeCoordHorizontalDeck j x) :=
    isSmoothNear_prodMk (isSmoothNear_const _ _) (isSmoothNear_prodMk (isSmoothNear_add (isSmoothNear_const _ _) (isSmoothNear_add (isSmoothNear_neg hlgS) hgamS')) (isSmoothNear_const _ _))
  have hPPS : IsSmoothNear (fun w : RealFourSpace => K.potentialPerturbation 0 (K.constants.lengthOffset + (-logNorm (realFourSpaceToComplexPair w).1 + rampedDepthCorrection K.constants.initialDepth .horizontalDeck (realFourSpaceToComplexPair w).2), 0))
      (K.tubeCoordHorizontalDeck j x) := by
    have := isSmoothNear_comp (f := fun q : ℝ × ℝ × ℝ => K.potentialPerturbation q.1 q.2) (by simp only [hg0]; exact hPPs) hgS
    exact this
  have hfun : u' = fun w : RealFourSpace => -2 * logNorm (realFourSpaceToComplexPair w).1 + K.constants.basePotential (scaleParameter K.constants K.gluing.depth) .horizontalDeck (realFourSpaceToComplexPair w).2 +
      K.potentialPerturbation 0 (K.constants.lengthOffset + (-logNorm (realFourSpaceToComplexPair w).1 + rampedDepthCorrection K.constants.initialDepth .horizontalDeck (realFourSpaceToComplexPair w).2), 0) := by
    funext w; simp only [hu'def, Function.comp_apply]; rw [tubeModelPotential_eq, tubeLogWeight_horizontalDeck, triangularEndDepthSum_horizontalDeck]
  have hu'S : IsSmoothNear u' (K.tubeCoordHorizontalDeck j x) := by
    rw [hfun]; exact isSmoothNear_add (isSmoothNear_add (isSmoothNear_mul (isSmoothNear_const _ _) hlgS) huBS) hPPS
  have hMM : K'.fullWidth ≤ K'.widthAt p x :=
    ((Fact.out : ProfileJetBounds).1 K hN p (BubblingData.height x) (K.baseDepth x) hPt.2.2.2).2.2.1
  have hze' : K'.interpolationWeight p x = 1 := interpolationWeight_eq_one K' p x hN hL hah hMM
  obtain ⟨hsm, hJev, -, hdetc, -⟩ := holomorphicMapCalculus_holds.smooth_complexLinear_realMap_of_analyticAt (Φ := Φc) (x := Φ₀ x) (by rw [hΦc]; exact analyticAt_exp_prod A' _)
  have hdet : Real.log (fderiv ℝ (realMapOfComplexPairMap Φc) (Φ₀ x)).det = r (Φ₀ x) := by
    rw [hdetc, hΦc, complexDerivDet_exp_prod, Complex.norm_exp, Real.log_pow, Real.log_exp, hrv]
    simp only [hA', Complex.add_re, Complex.ofReal_re, realFourSpaceToComplexPair_fst_re]
    push_cast; ring
  have hTi : (fderiv ℝ (realMapOfComplexPairMap Φc) (Φ₀ x)).IsInvertible := by
    apply isInvertible_of_det_ne_zero
    rw [hdetc, hΦc, complexDerivDet_exp_prod]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (Complex.exp_ne_zero _))
  have hr : IsSmoothNear r (Φ₀ x) := isSmoothNear_of_contDiff (contDiff_const.add (ContinuousLinearMap.contDiff _)) _
  have hr0 : complexSecondDeriv r (Φ₀ x) = 0 := complexSecondDerivCalculus_holds.complexSecondDeriv_const_add_linear _ _ _
  have hcore := isSmoothNear_and_carries_potentialFrame K' p c x hN hPt' hLow' hze' hPrim' hsm (hJev.mono fun y hy => Or.inl hy) hTi hφ hu'S
    hr hr0 hu hdet 1 (Or.inl ⟨rfl, hJev.self_of_nhds⟩)
  have hinv : (K'.frame p 0 x).IsInvertible :=
    (frameOfMetricCalculus_holds.isInvertible_frameOfMetric (θ := K'.widthShiftedCoframe p 0) (H := K'.blendedMetricMatrix p 0) TA'.2.1 hLow'.1.1).1
  exact ⟨hcore.1, carriesFrameFunctionAtPoint_id_comp hcar1 hinv hcore.2⟩

instance instFactFrameCarriedToHorizontalPosTube
    [Fact CoframeComplexSecondDerivCalculus] [Fact CoframeSpec] [Fact StandingHypothesesConsequences] [Fact ProfileJetBounds] [Fact CovariantUnderBaseDataChange] [Fact FibreDataCarrySpec] :
    Fact FrameCarriedToHorizontalPosTube := ⟨frameCarriedToHorizontalPosTube_of_specs⟩

end MonopoleEquations
