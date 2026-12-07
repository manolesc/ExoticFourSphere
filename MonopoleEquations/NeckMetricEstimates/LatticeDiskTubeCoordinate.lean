import MonopoleEquations.NeckMetricEstimates.LatticeDiskPluriharmonicCorrection
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.LatticeDiskPotentialFrame
open BubbleGluing

theorem continuous_height : Continuous fun y : RealFourSpace => BubblingData.height y := by
  have e : (fun y : RealFourSpace => BubblingData.height y) = fun y => -((realFourSpaceToComplexPair y).1.re) := rfl
  rw [e]; exact (Complex.continuous_re.comp (continuous_fst.comp contDiff_realFourSpaceToComplexPair.continuous)).neg

theorem logNorm_conj (a : ℂ) : logNorm (conj a) = logNorm a := by simp [logNorm]
theorem logNorm_exp (a : ℂ) : logNorm (exp a) = a.re := by simp [logNorm, Complex.norm_exp]

theorem twistedBaseCoord_comp_sub_eq_conjCLE_comp (K : BubblingData) (j k : ℤ) : (fun z => K.gluing.twistedBaseCoord (z - K.gluing.torusLattice j k)) =
    Complex.conjCLE ∘ (fun y => conj (K.gluing.twistedBaseCoord (y - K.gluing.torusLattice j k))) := by
  funext z; simp

theorem eventually_contDiffAt_and_isInvertible_of_isRegular {K : BubblingData} {j k : ℤ} {ph : ℂ → ℂ} {z0 : ℂ} (h : ∀ᶠ y in 𝓝 z0, IsRegularFibreDataAt (horizontalNegFibreData K j k ph) y) :
    ∀ᶠ z in 𝓝 z0, ContDiffAt ℝ ∞ (fun z => K.gluing.twistedBaseCoord (z - K.gluing.torusLattice j k)) z ∧
      (fderiv ℝ (fun z => K.gluing.twistedBaseCoord (z - K.gluing.torusLattice j k)) z).IsInvertible := by
  filter_upwards [h] with z hz
  obtain ⟨hZ, -, hinv, -⟩ := hz
  rw [twistedBaseCoord_comp_sub_eq_conjCLE_comp]
  refine ⟨Complex.conjCLE.contDiff.contDiffAt.comp z hZ.self_of_nhds, ?_⟩
  rw [ContinuousLinearEquiv.comp_fderiv]
  exact ContinuousLinearMap.IsInvertible.comp ⟨Complex.conjCLE, rfl⟩ hinv

variable [Fact CoframeComplexSecondDerivCalculus] [Fact CoframeSpec] [Fact ProfileJetBounds] [Fact CovariantUnderBaseDataChange] [Fact FibreDataCarrySpec]

theorem isSmoothNear_and_carries_tubeCoordHorizontalNeg (K : BubblingData) (D : ℝ × ℝ → ℂ) (CB c : ℝ) (hK : K.StandingHypotheses D CB) (hc : K.UniformlyPositive c) (p : ℝ) (j k : ℤ)
    (x : RealFourSpace) (hx : x ∈ K.gluingRegion p) (hz : (realFourSpaceToComplexPair x).2 ∈ K.gluing.latticeDiskRegion j k)
    (hreg : BubblingData.height x < K.kappa * K.gluing.depth ∨ 3 * K.kappa * K.gluing.depth < K.constants.lengthOffset + K.baseDepth x) :
    IsSmoothNear (K.tubeCoordHorizontalNeg j k) x ∧ CarriesFrameFunctionAtPoint (K.frame p 0) (potentialFrame (K.constants.tubeModelPotential (scaleParameter K.constants K.gluing.depth) .horizontalNeg ∘ realFourSpaceToComplexPair)) (K.logVolumeRatio p 0)
      (potentialLogVolume (K.constants.tubeModelPotential (scaleParameter K.constants K.gluing.depth) .horizontalNeg ∘ realFourSpaceToComplexPair)) (K.tubeCoordHorizontalNeg j k) (-1) x := by
  obtain ⟨hNum, -, -, -, -, -, -, hB⟩ := hK
  have hL := one_lt_depth_of_numericalHypotheses hNum
  have hk : 0 < K.kappa := hNum.2.1
  have hA : 1 ≤ K.constants.lengthOffset := hNum.1
  obtain ⟨ph, hph, hexp, hcar⟩ := hB.exists_local_log_of_mem_bubbleBase j k (realFourSpaceToComplexPair x).2 hz
  change CarriesHolomorphicallyAt (K.baseData.baseData 0) (horizontalNegFibreData K j k ph) id (realFourSpaceToComplexPair x).2 at hcar
  obtain ⟨hPt, hLow⟩ := hc.2 p 0 x hx
  have hBC := (Fact.out : FibreDataCarrySpec)
  obtain ⟨hreg', -⟩ := hBC.2.2.2.1 _ _ _ hPt.1 hcar
  have hPt' : (K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth).IsRegularPoint p 0 x := ⟨hreg', hPt.2.1, hPt.2.2.1, hPt.2.2.2⟩
  have hCov := (Fact.out : CovariantUnderBaseDataChange) K (K.baseData.baseData 0) (horizontalNegFibreData K j k ph) K.baseData.depth K.baseData.depth id p x 0 c hNum hPt
    (by rw [baseMapLift_id]; exact hPt') hcar (Eventually.of_forall fun _ => rfl)
  have e1 : ∀ y : RealFourSpace, BubblingData.baseMapLift id y + complexPairToRealFourSpace (((0 : ℝ) : ℂ) * Complex.I, 0) = y := by
    intro y; rw [baseMapLift_id]; simp; exact complexPairToRealFourSpace_zero
  dsimp only at hCov
  simp only [e1] at hCov
  obtain ⟨-, hiff, hcarP⟩ := hCov
  have hLow' : (K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth).IsUniformlyPositive p 0 x c := hiff.1 hLow
  have hCar1 : CarriesFrameFunctionAtPoint (K.frame p 0) ((K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth).frame p 0) (K.logVolumeRatio p 0)
      ((K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth).logVolumeRatio p 0) id 1 x := hcarP hLow
  obtain ⟨⟨ph2, hph2, hα2, hPrim⟩, hetaI, -, hu', -⟩ := (Fact.out : CoframeSpec) (K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth) p 0 x hNum hPt'
  have hze : (K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth).interpolationWeight p x = 1 := interpolationWeight_eq_one hL hk (by linarith) p x hreg
  obtain ⟨hHm, -, hor⟩ := hLow'
  have hHl : (K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth).complexSecondDerivMatrix p 0 x ∈ posDefComplexLinearOperators ∧
      (K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth).widthShiftedCoframe p 0 x = (K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth).coframe 0 x := by
    rcases hor with ⟨h1, h2, -⟩ | h
    · exact ⟨h1, h2⟩
    · have := h.self_of_nhds
      simp only at this
      rw [hze] at this; norm_num at this
  have he_eq : (K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth).frame p 0 x = frameOfMetric ((K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth).coframe 0)
      (coframeComplexSecondDeriv ((K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth).coframe 0) ((K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth).potential p 0)) x := by
    have : (K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth).blendedMetricMatrix p 0 x = (K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth).complexSecondDerivMatrix p 0 x := by
      unfold BubblingData.blendedMetricMatrix; rw [hze]; simp
    show frameOfMetric _ _ x = _
    unfold frameOfMetric; rw [this, hHl.2]; rfl
  have hf_eq : (K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth).logVolumeRatio p 0 x = halfLogDetSub (coframeComplexSecondDeriv ((K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth).coframe 0)
      ((K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth).potential p 0)) ((K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth).potential p 0) x := by
    unfold BubblingData.logVolumeRatio; rw [hze, one_mul]; rfl
  have hinv : ((K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth).frame p 0 x).IsInvertible := (frameOfMetricCalculus_holds.isInvertible_frameOfMetric hetaI hHm.1).1
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℂ, C0 = (K.constants.lengthOffset : ℂ) + (ph (realFourSpaceToComplexPair x).2 - ph2 (realFourSpaceToComplexPair x).2) := ⟨_, rfl⟩
  have hconst : ∀ᶠ z in 𝓝 (realFourSpaceToComplexPair x).2, ph z = ph2 z + (ph (realFourSpaceToComplexPair x).2 - ph2 (realFourSpaceToComplexPair x).2) :=
    eventually_eq_add_const_of_fderiv_eq hph hph2 (hα2.mono fun y hy => by exact hy)
  have hre : ∀ᶠ z in 𝓝 (realFourSpaceToComplexPair x).2, (ph z).re = rampedDepthCorrection K.constants.initialDepth .horizontalNeg (K.gluing.twistedBaseCoord (z - K.gluing.torusLattice j k)) :=
    hexp.mono fun z hz => re_eq_of_exp_eq_mul_unitVector hz
  have hlt : ∀ᶠ z in 𝓝 (realFourSpaceToComplexPair x).2, K.constants.triangularEndDepthSum .horizontalNeg (K.gluing.twistedBaseCoord (z - K.gluing.torusLattice j k)) = K.baseData.depth z :=
    (eventually_mem_latticeDiskRegion hB (by linarith) hz).mono fun z hz => (hB.depth_eq_triangularEndDepthSum_of_mem j k z hz).symm
  have hvals : ∀ᶠ y in 𝓝 x, realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k y) =
      (conj (exp (C0 + ((realFourSpaceToComplexPair y).1 + ph2 (realFourSpaceToComplexPair y).2))), K.gluing.twistedBaseCoord ((realFourSpaceToComplexPair y).2 - K.gluing.torusLattice j k)) := by
    filter_upwards [eventually_nhds_of_eventually_nhds_snd hexp, eventually_nhds_of_eventually_nhds_snd hconst] with y h1 h2
    dsimp only [BubblingData.tubeCoordHorizontalNeg]
    rw [realFourSpaceToComplexPair_complexPairToRealFourSpace, ← h1, ← Complex.exp_add, h2, hC0]
    congr 3; ring
  have hkey : ∀ᶠ y in 𝓝 x, (C0 + ((realFourSpaceToComplexPair y).1 + ph2 (realFourSpaceToComplexPair y).2)).re =
      K.constants.lengthOffset - BubblingData.height y + rampedDepthCorrection K.constants.initialDepth .horizontalNeg (K.gluing.twistedBaseCoord ((realFourSpaceToComplexPair y).2 - K.gluing.torusLattice j k)) := by
    filter_upwards [eventually_nhds_of_eventually_nhds_snd hconst, eventually_nhds_of_eventually_nhds_snd hre] with y h2 h3
    have h2' := congrArg Complex.re h2
    simp only [Complex.add_re, Complex.sub_re] at h2'
    rw [hC0]
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
    have : BubblingData.height y = -(realFourSpaceToComplexPair y).1.re := rfl
    rw [this]; linarith
  have hφT : ∀ᶠ y in 𝓝 x, K.tubeCoordHorizontalNeg j k y = realMapOfComplexPairMap (conjComplexPair ∘ expFirstCoord C0)
      ((fun y => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph2 (realFourSpaceToComplexPair y).2, (horizontalNegFibreData K j k ph).coord (realFourSpaceToComplexPair y).2)) y) := by
    filter_upwards [hvals] with y hy
    rw [← complexPairToRealFourSpace_realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k y), hy]
    simp only [realMapOfComplexPairMap, Function.comp_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace, expFirstCoord, conjComplexPair, horizontalNegFibreData, Complex.conj_conj]
  have hbe_c : ContinuousAt (fun y : RealFourSpace => K.baseDepth y) x :=
    ContinuousAt.comp (g := K.baseData.depth) (f := fun y : RealFourSpace => (realFourSpaceToComplexPair y).2) hPt.2.1.self_of_nhds.continuousAt
      (continuous_snd.comp contDiff_realFourSpaceToComplexPair.continuous).continuousAt
  have hreg_ev : ∀ᶠ y in 𝓝 x, BubblingData.height y < K.kappa * K.gluing.depth ∨ 3 * K.kappa * K.gluing.depth < K.constants.lengthOffset + K.baseDepth y := by
    rcases hreg with h | h
    · exact (continuous_height.continuousAt.tendsto.eventually (eventually_lt_nhds h)).mono fun y hy => Or.inl hy
    · exact ((continuousAt_const.add hbe_c).tendsto.eventually (eventually_gt_nhds h)).mono
        fun y hy => Or.inr hy
  have htL : scaleParameter K.constants K.gluing.depth = K.fullWidth⁻¹ := rfl
  have hmD : faceMultiplicity .horizontalNeg = 1 := by simp [faceMultiplicity, isVertical]
  have h2re : ∀ w : ℂ, (2 * w).re = 2 * w.re := fun w => by simp
  have hur : ∀ᶠ y in 𝓝 x, (K.withBaseData (horizontalNegFibreData K j k ph) K.baseData.depth).potential p 0 y =
      (K.constants.tubeModelPotential (scaleParameter K.constants K.gluing.depth) .horizontalNeg ∘ realFourSpaceToComplexPair) (K.tubeCoordHorizontalNeg j k y) +
        pluriharmonicCorrection C0 ((fun y => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph2 (realFourSpaceToComplexPair y).2, (horizontalNegFibreData K j k ph).coord (realFourSpaceToComplexPair y).2)) y) := by
    filter_upwards [hreg_ev, hvals, hkey, eventually_nhds_of_eventually_nhds_snd hlt] with y hr1 hy hk1 h4
    simp only [Function.comp_apply, hy, pluriharmonicCorrection, realFourSpaceToComplexPair_complexPairToRealFourSpace]
    show (horizontalNegFibreData K j k ph).logDensity (realFourSpaceToComplexPair y).2 + K.potentialPerturbation p (BubblingData.height y, K.baseDepth y) = _
    rw [potentialPerturbation_eq_of_height_lt_or_lt_depth hL hk _ _ _ hr1]
    simp only [ConstantChoice.tubeModelPotential, tubeLogWeight, hmD, logNorm_conj, logNorm_exp, hk1, h4, horizontalNegFibreData, htL, h2re, BubblingData.baseDepth]
    ring_nf
  have hx0 := hvals.self_of_nhds
  have hk0 := hkey.self_of_nhds
  have hlt0 := hlt.self_of_nhds
  have hg := eventually_contDiffAt_and_isInvertible_of_isRegular (hBC.1 _ _ hreg')
  have huB : IsSmoothNear (K.constants.basePotential (scaleParameter K.constants K.gluing.depth) .horizontalNeg) (K.gluing.twistedBaseCoord ((realFourSpaceToComplexPair x).2 - K.gluing.torusLattice j k)) :=
    isSmoothNear_of_comp_localDiffeo (Z := fun z => K.gluing.twistedBaseCoord (z - K.gluing.torusLattice j k)) (z := (realFourSpaceToComplexPair x).2) hg hreg'.2.1 (Eventually.of_forall fun _ => rfl)
  have hgam : IsSmoothNear (rampedDepthCorrection K.constants.initialDepth .horizontalNeg) (K.gluing.twistedBaseCoord ((realFourSpaceToComplexPair x).2 - K.gluing.torusLattice j k)) :=
    isSmoothNear_of_comp_localDiffeo (Z := fun z => K.gluing.twistedBaseCoord (z - K.gluing.torusLattice j k)) (z := (realFourSpaceToComplexPair x).2) hg (G0 := fun z => (ph z).re) (isSmoothNear_comp (f := Complex.reCLM) (isSmoothNear_of_contDiff Complex.reCLM.contDiff _) hph)
      (hre.mono fun z h => h.symm)
  have hltS : IsSmoothNear (K.constants.triangularEndDepthSum .horizontalNeg) (K.gluing.twistedBaseCoord ((realFourSpaceToComplexPair x).2 - K.gluing.torusLattice j k)) := isSmoothNear_of_comp_localDiffeo (Z := fun z => K.gluing.twistedBaseCoord (z - K.gluing.torusLattice j k)) (z := (realFourSpaceToComplexPair x).2) hg hPt.2.1 hlt
  have hν0 : (realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k x)).1 ≠ 0 := by rw [hx0]; simp [Complex.exp_ne_zero]
  have hq2 : (realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k x)).2 = K.gluing.twistedBaseCoord ((realFourSpaceToComplexPair x).2 - K.gluing.torusLattice j k) := by rw [hx0]
  have s1 : IsSmoothNear (fun q : ℂ × ℂ => logNorm q.1) (realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k x)) :=
    isSmoothNear_comp (f := logNorm) (isSmoothNear_logNorm hν0) (isSmoothNear_of_contDiff contDiff_fst _)
  have s2 : IsSmoothNear (fun q : ℂ × ℂ => K.constants.basePotential (scaleParameter K.constants K.gluing.depth) .horizontalNeg q.2) (realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k x)) :=
    isSmoothNear_comp (f := K.constants.basePotential (scaleParameter K.constants K.gluing.depth) .horizontalNeg) (by rw [hq2]; exact huB) (isSmoothNear_of_contDiff contDiff_snd _)
  have s3 : IsSmoothNear (fun q : ℂ × ℂ => rampedDepthCorrection K.constants.initialDepth .horizontalNeg q.2) (realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k x)) :=
    isSmoothNear_comp (f := rampedDepthCorrection K.constants.initialDepth .horizontalNeg) (by rw [hq2]; exact hgam) (isSmoothNear_of_contDiff contDiff_snd _)
  have s4 : IsSmoothNear (fun q : ℂ × ℂ => K.constants.triangularEndDepthSum .horizontalNeg q.2) (realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k x)) :=
    isSmoothNear_comp (f := K.constants.triangularEndDepthSum .horizontalNeg) (by rw [hq2]; exact hltS) (isSmoothNear_of_contDiff contDiff_snd _)
  have heq₁ : K.constants.lengthOffset + (-logNorm (realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k x)).1 + rampedDepthCorrection K.constants.initialDepth .horizontalNeg (realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k x)).2) = BubblingData.height x := by
    rw [hx0]; simp only [logNorm_conj, logNorm_exp, hk0]; ring
  have heq₂ : K.constants.triangularEndDepthSum .horizontalNeg (realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k x)).2 = K.baseDepth x := by rw [hq2]; exact hlt0
  have sa : IsSmoothNear (fun q : ℂ × ℂ => K.constants.lengthOffset + (-logNorm q.1 + rampedDepthCorrection K.constants.initialDepth .horizontalNeg q.2)) (realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k x)) :=
    isSmoothNear_add (isSmoothNear_const _ _) (isSmoothNear_add (isSmoothNear_neg s1) s3)
  have s5 : IsSmoothNear (fun q : ℂ × ℂ => (p, (K.constants.lengthOffset + (-logNorm q.1 + rampedDepthCorrection K.constants.initialDepth .horizontalNeg q.2), K.constants.triangularEndDepthSum .horizontalNeg q.2)))
      (realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k x)) := isSmoothNear_prod (isSmoothNear_const p _) (isSmoothNear_prod sa s4)
  have hPP := ((Fact.out : ProfileJetBounds).1 K hNum p (BubblingData.height x) (K.baseDepth x) hPt.2.2.2).1
  have hPP' : IsSmoothNear (fun z : ℝ × ℝ × ℝ => K.potentialPerturbation z.1 z.2)
      (p, (K.constants.lengthOffset + (-logNorm (realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k x)).1 + rampedDepthCorrection K.constants.initialDepth .horizontalNeg (realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k x)).2),
        K.constants.triangularEndDepthSum .horizontalNeg (realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k x)).2)) := by
    rw [heq₁, heq₂]; exact hPP
  have sPP := isSmoothNear_comp (g := fun q : ℂ × ℂ => (p, (K.constants.lengthOffset + (-logNorm q.1 + rampedDepthCorrection K.constants.initialDepth .horizontalNeg q.2), K.constants.triangularEndDepthSum .horizontalNeg q.2)))
    (x := realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k x)) hPP' s5
  have sF : IsSmoothNear (fun q : ℂ × ℂ => -2 * logNorm q.1 + K.constants.basePotential (scaleParameter K.constants K.gluing.depth) .horizontalNeg q.2 +
      K.potentialPerturbation p (K.constants.lengthOffset + (-logNorm q.1 + rampedDepthCorrection K.constants.initialDepth .horizontalNeg q.2), K.constants.triangularEndDepthSum .horizontalNeg q.2)) (realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k x)) :=
    isSmoothNear_add (isSmoothNear_add (isSmoothNear_mul (isSmoothNear_const (-2 : ℝ) _) s1) s2) (by simpa only [Function.comp_def] using sPP)
  have hregq : ∀ᶠ q in 𝓝 (realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k x)), K.constants.lengthOffset + (-logNorm q.1 + rampedDepthCorrection K.constants.initialDepth .horizontalNeg q.2) < K.kappa * K.gluing.depth ∨
      3 * K.kappa * K.gluing.depth < K.constants.lengthOffset + K.constants.triangularEndDepthSum .horizontalNeg q.2 := by
    rcases hreg with h | h
    · rw [← heq₁] at h
      exact (sa.self_of_nhds.continuousAt.tendsto.eventually (eventually_lt_nhds h)).mono fun q hq => Or.inl hq
    · rw [← heq₂] at h
      exact ((continuousAt_const.add s4.self_of_nhds.continuousAt).tendsto.eventually
        (eventually_gt_nhds h)).mono fun q hq => Or.inr hq
  have huT : IsSmoothNear (K.constants.tubeModelPotential (scaleParameter K.constants K.gluing.depth) .horizontalNeg) (realFourSpaceToComplexPair (K.tubeCoordHorizontalNeg j k x)) := by
    refine isSmoothNear_congr sF ?_
    filter_upwards [hregq] with q hq
    rw [potentialPerturbation_eq_of_height_lt_or_lt_depth hL hk _ _ _ hq]
    simp only [ConstantChoice.tubeModelPotential, tubeLogWeight, hmD, htL]
    ring_nf
  have huu : IsSmoothNear (K.constants.tubeModelPotential (scaleParameter K.constants K.gluing.depth) .horizontalNeg ∘ realFourSpaceToComplexPair) (K.tubeCoordHorizontalNeg j k x) := isSmoothNear_comp huT (isSmoothNear_of_contDiff contDiff_realFourSpaceToComplexPair _)
  obtain ⟨hTs, hTa, hTd⟩ := holomorphicMapCalculus_holds.smooth_antilinear_conjComp_of_analyticAt (analyticAt_expFirstCoord C0
    (realFourSpaceToComplexPair ((fun y => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph2 (realFourSpaceToComplexPair y).2, (horizontalNegFibreData K j k ph).coord (realFourSpaceToComplexPair y).2)) x)))
  have hdet : Real.log (fderiv ℝ (realMapOfComplexPairMap (conjComplexPair ∘ expFirstCoord C0))
      ((fun y => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph2 (realFourSpaceToComplexPair y).2, (horizontalNegFibreData K j k ph).coord (realFourSpaceToComplexPair y).2)) x)).det =
      pluriharmonicCorrection C0 ((fun y => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph2 (realFourSpaceToComplexPair y).2, (horizontalNegFibreData K j k ph).coord (realFourSpaceToComplexPair y).2)) x) := by
    rw [hTd, complexDerivDet_expFirstCoord, Complex.norm_exp, Real.log_pow, Real.log_exp]
    unfold pluriharmonicCorrection; rw [h2re]; push_cast; ring
  have hTi : (fderiv ℝ (realMapOfComplexPairMap (conjComplexPair ∘ expFirstCoord C0))
      ((fun y => complexPairToRealFourSpace ((realFourSpaceToComplexPair y).1 + ph2 (realFourSpaceToComplexPair y).2, (horizontalNegFibreData K j k ph).coord (realFourSpaceToComplexPair y).2)) x)).IsInvertible :=
    isInvertible_of_det_ne_zero (by rw [hTd, complexDerivDet_expFirstCoord]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 (Complex.exp_ne_zero _)))
  have hsm13 : IsSmoothNear (K.tubeCoordHorizontalNeg j k) x := isSmoothNear_congr (isSmoothNear_comp (f := realMapOfComplexPairMap (conjComplexPair ∘ expFirstCoord C0)) hTs hPrim.1) (hφT.mono fun y hy => hy.symm)
  have hmain := carriesFrameFunctionAtPoint_potentialFrame_of_holomorphic hPrim hu' hHl.1 hsm13 huu hTs (hTa.mono fun y hy => Or.inr hy) hTa.self_of_nhds hTi
    hφT (pluriharmonicCorrection_smooth_and_complexSecondDeriv_zero C0 _).1 (pluriharmonicCorrection_smooth_and_complexSecondDeriv_zero C0 _).2 hur hdet
  exact ⟨hsm13, carriesFrameFunctionAtPoint_id_trans hCar1 hinv (carriesFrameFunctionAtPoint_congr he_eq hf_eq hmain)⟩

end MonopoleEquations.LatticeDiskPotentialFrame
