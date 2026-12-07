import MonopoleEquations.GeometricFamilyAssembly.NeckPointSectorRelations
import MonopoleEquations.GeometricFamilyAssembly.NeckPotential
open scoped ContDiff Topology Real ComplexConjugate
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing.NeckCharts

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ComplexTwoSpace) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]
theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by ext i; fin_cases i <;> simp [complexPairToRealFourSpace, realFourSpaceToComplexPair]
theorem realMapOfComplexPairMap_comp (f h : ComplexTwoSpace → ComplexTwoSpace) : realMapOfComplexPairMap (f ∘ h) = realMapOfComplexPairMap f ∘ realMapOfComplexPairMap h := by
  funext x; simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem endDepth_le_one {D : TubeFace} (hD : IsNeckFace D) {w : ℂ} (hw : IsNearPlusMinusI w) (j : Fin 3) : endDepth D j w ≤ 1 := by
  obtain ⟨b1, b2, b3, -, -⟩ := hw.norm_bounds
  have l1 := Real.one_sub_inv_le_log_of_pos (show 0 < ‖w‖ by linarith)
  have l2 := Real.log_le_sub_one_of_pos (show 0 < ‖w‖ by linarith)
  have i1 : ‖w‖⁻¹ ≤ 5 / 4 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have x1 : 1 / 2 ≤ ‖localCoordAtOne w‖ := by
    have a : ‖w + 1‖ ≤ 5 / 2 := by have := norm_add_le w 1; norm_num at this; linarith
    have b : 0 < ‖w + 1‖ := by
      have := Complex.abs_im_le_norm (w + 1); simp at this; linarith [hw.2.1]
    unfold localCoordAtOne; rw [norm_div, norm_mul, le_div_iff₀ b]; norm_num; linarith
  have l3 := Real.one_sub_inv_le_log_of_pos (show 0 < ‖localCoordAtOne w‖ by linarith)
  have i2 : ‖localCoordAtOne w‖⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  rcases hD with rfl | rfl <;> fin_cases j <;> simp [endDepth, isVertical, logNorm] <;> linarith
theorem smoothRamp_eq_zero_of_le {a s : ℝ} (h : s ≤ a) : smoothRamp a s = 0 := by
  rw [smoothRamp, show smoothStep (s - a) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
theorem tubeLogWeight_eq_neg_logNorm {D : TubeFace} (hD : IsNeckFace D) {p : ComplexTwoSpace} (hw : IsNearPlusMinusI p.2) {a : ℝ} (ha : 1 ≤ a) : tubeLogWeight a D p = -logNorm p.1 := by
  rw [tubeLogWeight, rampedDepthCorrection, smoothRamp_eq_zero_of_le ((endDepth_le_one hD hw _).trans ha)]
  rcases hD with rfl | rfl <;> simp [faceMultiplicity, isVertical]
theorem neighbourDepth_eq_zero (c : ConstantChoice) {D : TubeFace} (hD : IsNeckFace D) {w : ℂ} (hw : IsNearPlusMinusI w) (ha : 1 ≤ c.initialDepth) (j : Fin 3) : c.neighbourDepth D j w = 0 :=
  smoothRamp_eq_zero_of_le ((endDepth_le_one hD hw _).trans ha)
theorem tubeModelPotential_eq (c : ConstantChoice) {D : TubeFace} (hD : IsNeckFace D) {p : ComplexTwoSpace} (hw : IsNearPlusMinusI p.2) (ha : 1 ≤ c.initialDepth) (h3 : 0 ≤ c.terminalDepth)
    (hA : 0 < c.lengthOffset) (t : ℝ) :
    c.tubeModelPotential t D p = -2 * logNorm p.1 + pantsLogDensity p.2 + (selfInteractionTerm c.lengthOffset t (-logNorm p.1) + farInteractionTerm c.lengthOffset t (-logNorm p.1)) := by
  have z : smoothStep (-c.terminalDepth) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  have G0 : selfInteractionTerm c.lengthOffset t 0 = 0 := by simp [selfInteractionTerm, hA.ne']
  have F0 : farInteractionTerm c.lengthOffset t 0 = 0 := by simp [farInteractionTerm]
  simp [ConstantChoice.tubeModelPotential, ConstantChoice.basePotential, ConstantChoice.triangularEndDepthSum, neighbourDepth_eq_zero c hD hw ha, tubeLogWeight_eq_neg_logNorm hD hw ha, z, G0, F0, add_assoc]
def loopLogConstant (A m : ℝ) : ℝ := 2 * Real.log π - logSincProfile (m⁻¹ * A) - logSincProfile (1 - m⁻¹ * A)
theorem selfInteractionTerm_add_farInteractionTerm [Fact ProfileFunctionProperties] {A m l : ℝ} (hA : 0 < A) (hm : A < m) (h0 : 0 < A + l) (h1 : A + l < m) :
    selfInteractionTerm A m⁻¹ l + farInteractionTerm A m⁻¹ l = -2 * Real.log (Real.sin (π * (A + l) / m)) + loopLogConstant A m := by
  have m0 : 0 < m := by linarith
  have y1 : m⁻¹ * (A + l) < 1 := by rw [inv_mul_lt_iff₀ m0]; linarith
  have s := (Fact.out : ProfileFunctionProperties).profile_add_profile_one_sub (m⁻¹ * (A + l)) ⟨by positivity, y1⟩
  have sp := NeckPotential.sin_pi_mul_sub_div_pos (A := A) (m := m) (s := -l) (by linarith) (by linarith)
  rw [sub_neg_eq_add] at sp
  rw [show π * (m⁻¹ * (A + l)) = π * (A + l) / m by ring, Real.log_div sp.ne' Real.pi_pos.ne'] at s
  rw [(Fact.out : ProfileFunctionProperties).ownTerm_eq_sub_profile A m⁻¹ l hA (by positivity) (by rw [inv_mul_lt_iff₀ m0]; linarith) h0 y1, farInteractionTerm, loopLogConstant]
  linarith

theorem complexDerivDet_map_fst {h : ℂ → ℂ} {h' : ℂ} {z : ComplexTwoSpace} (hh : HasDerivAt h h' z.1) :
    complexDerivDet (fun z : ComplexTwoSpace => (h z.1, z.2)) z = h' := by
  have : HasFDerivAt (fun z : ComplexTwoSpace => (h z.1, z.2)) _ z :=
    (hh.comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℂ))).prodMk (hasFDerivAt_snd (𝕜 := ℂ))
  simp [complexDerivDet, this.fderiv]
def expFirst (z : ComplexTwoSpace) : ComplexTwoSpace := (Complex.exp z.1, z.2)
def reflectedExpFirst (g : GluingData) (z : ComplexTwoSpace) : ComplexTwoSpace := (-(g.expNegDepth : ℂ) ^ 2 * Complex.exp (-z.1), z.2)
def gluedExpFirst (g : GluingData) (z : ComplexTwoSpace) : ComplexTwoSpace := g.normalizedHorizontalGluingMap (expFirst z)
theorem gluedExpFirst_eq_conjComplexPair_comp (g : GluingData) : gluedExpFirst g = MonopoleEquations.conjComplexPair ∘ reflectedExpFirst g := by
  funext z; simp [gluedExpFirst, GluingData.normalizedHorizontalGluingMap, expFirst, reflectedExpFirst, MonopoleEquations.conjComplexPair, Complex.exp_neg, div_eq_mul_inv]
theorem complexDerivDet_expFirst (z : ComplexTwoSpace) : complexDerivDet expFirst z = Complex.exp z.1 := complexDerivDet_map_fst (Complex.hasDerivAt_exp z.1)
theorem complexDerivDet_reflectedExpFirst (g : GluingData) (z : ComplexTwoSpace) : complexDerivDet (reflectedExpFirst g) z = (g.expNegDepth : ℂ) ^ 2 * Complex.exp (-z.1) := by
  have := complexDerivDet_map_fst (z := z) (((hasDerivAt_id z.1).neg.cexp).const_mul (-(g.expNegDepth : ℂ) ^ 2))
  exact this.trans (by simp)
theorem ofReal_expNegDepth_ne_zero (g : GluingData) : (g.expNegDepth : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
theorem analyticAt_reflectedExpFirst (g : GluingData) (z : ComplexTwoSpace) : AnalyticAt ℂ (reflectedExpFirst g) z :=
  (analyticAt_const.mul analyticAt_fst.neg.cexp).prod analyticAt_snd
theorem isHolomorphicWithSignAt_expFirst (z : ComplexTwoSpace) : IsHolomorphicWithSignAt expFirst 1 z :=
  Or.inl ⟨rfl, analyticAt_fst.cexp.prod analyticAt_snd, by rw [complexDerivDet_expFirst]; exact Complex.exp_ne_zero _⟩
theorem isHolomorphicWithSignAt_gluedExpFirst (g : GluingData) (z : ComplexTwoSpace) : IsHolomorphicWithSignAt (gluedExpFirst g) (-1) z :=
  Or.inr ⟨rfl, reflectedExpFirst g, by rw [gluedExpFirst_eq_conjComplexPair_comp], analyticAt_reflectedExpFirst g z,
    by rw [complexDerivDet_reflectedExpFirst]; exact mul_ne_zero (pow_ne_zero _ (ofReal_expNegDepth_ne_zero g)) (Complex.exp_ne_zero _)⟩
theorem logNorm_expFirst_fst (z : ComplexTwoSpace) : logNorm (expFirst z).1 = z.1.re := by simp [expFirst, logNorm, Complex.norm_exp]
theorem logNorm_gluedExpFirst_fst (g : GluingData) (z : ComplexTwoSpace) : logNorm (gluedExpFirst g z).1 = -2 * g.depth - z.1.re := by
  simp only [gluedExpFirst, GluingData.normalizedHorizontalGluingMap, expFirst, logNorm, norm_div, norm_neg, norm_pow, Complex.norm_real, Complex.norm_conj, Complex.norm_exp,
    GluingData.expNegDepth, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_exp, Real.log_exp]; push_cast; ring
theorem logAbsDetFDeriv_expFirst [Fact LogAbsDetFDerivPullbackProperties] (z : ComplexTwoSpace) : logAbsDetFDeriv expFirst z = 2 * logNorm (expFirst z).1 := by
  rw [(((Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt expFirst 1 z (isHolomorphicWithSignAt_expFirst z)).2.2.2 rfl).1, complexDerivDet_expFirst]; rfl
theorem logJac_gluedExpFirst [Fact LogAbsDetFDerivPullbackProperties] [Fact HolomorphicMapCalculus] (g : GluingData) (z : ComplexTwoSpace) : logAbsDetFDeriv (gluedExpFirst g) z = 2 * logNorm (gluedExpFirst g z).1 := by
  have h := ((Fact.out : HolomorphicMapCalculus).smooth_antilinear_conjComp_of_analyticAt (Φ := reflectedExpFirst g) (x := complexPairToRealFourSpace z) (by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact analyticAt_reflectedExpFirst g z)).2.2
  rw [(Fact.out : LogAbsDetFDerivPullbackProperties).det_fderiv_real_eq_det_fderiv, realFourSpaceToComplexPair_complexPairToRealFourSpace, ← gluedExpFirst_eq_conjComplexPair_comp] at h
  rw [logAbsDetFDeriv, h, abs_of_nonneg (sq_nonneg _), Real.log_pow, complexDerivDet_reflectedExpFirst, gluedExpFirst_eq_conjComplexPair_comp]
  simp [logNorm, MonopoleEquations.conjComplexPair, reflectedExpFirst]

theorem bounds_of_mem_neckRegion {A m : ℝ} {z : ComplexTwoSpace} (h : complexPairToRealFourSpace z ∈ neckSlabRegion A m) : IsNearPlusMinusI z.2 ∧ 0 < A - z.1.re ∧ A - z.1.re < m := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  simp [complexPairToRealFourSpace] at h0 h1 h2 h3 h4
  refine ⟨⟨by simpa using h2, ?_, ?_⟩, by linarith, by linarith⟩ <;> rw [abs_of_pos (by linarith)] <;> linarith

theorem neckPotential_add_eq_pullbackPotential [Fact ProfileFunctionProperties] [Fact LogAbsDetFDerivPullbackProperties] [Fact HolomorphicMapCalculus] [Fact FaceSymmetryProperties] (c : ConstantChoice) (g : GluingData) (ha : 1 ≤ c.initialDepth) (h3 : 0 ≤ c.terminalDepth)
    (hA : 0 < c.lengthOffset) (hL : 0 ≤ g.depth) {z : ComplexTwoSpace} (h : complexPairToRealFourSpace z ∈ neckSlabRegion c.lengthOffset (2 * g.depth + 2 * c.lengthOffset)) :
    neckPotential c.lengthOffset (2 * g.depth + 2 * c.lengthOffset) (complexPairToRealFourSpace z) + loopLogConstant c.lengthOffset (2 * g.depth + 2 * c.lengthOffset) = volumeFormPullback (c.tubeModelPotential (scaleParameter c g.depth) .horizontal) expFirst z ∧
    neckPotential c.lengthOffset (2 * g.depth + 2 * c.lengthOffset) (complexPairToRealFourSpace z) + loopLogConstant c.lengthOffset (2 * g.depth + 2 * c.lengthOffset) = volumeFormPullback (c.tubeModelPotential (scaleParameter c g.depth) .horizontalNegDeck) (gluedExpFirst g) z := by
  obtain ⟨hw, h0, h1⟩ := bounds_of_mem_neckRegion h
  have e0 : complexPairToRealFourSpace z 0 = z.1.re := by simp [complexPairToRealFourSpace]
  constructor
  · rw [volumeFormPullback, tubeModelPotential_eq c (Or.inl rfl) (p := expFirst z) hw ha h3 hA, logAbsDetFDeriv_expFirst, logNorm_expFirst_fst, scaleParameter,
      selfInteractionTerm_add_farInteractionTerm hA (by linarith) (by linarith) (by linarith), neckPotential, realFourSpaceToComplexPair_complexPairToRealFourSpace, e0, ← sub_eq_add_neg]
    simp only [expFirst]; ring
  · have hu : pantsLogDensity (gluedExpFirst g z).2 = pantsLogDensity z.2 := ((Fact.out : FaceSymmetryProperties).planePotential_invariant_strictSubharmonic z.2 hw.norm_bounds.2.2.2.1 hw.norm_bounds.2.2.2.2).2.1
    have hs : Real.sin (π * (c.lengthOffset + -(-2 * g.depth - z.1.re)) / (2 * g.depth + 2 * c.lengthOffset)) =
        Real.sin (π * (c.lengthOffset - z.1.re) / (2 * g.depth + 2 * c.lengthOffset)) := by
      rw [← Real.sin_pi_sub]; congr 1; field_simp; ring
    rw [volumeFormPullback, tubeModelPotential_eq c (Or.inr rfl) (p := gluedExpFirst g z) hw.conj ha h3 hA, logJac_gluedExpFirst, logNorm_gluedExpFirst_fst, scaleParameter,
      selfInteractionTerm_add_farInteractionTerm hA (by linarith) (by linarith) (by linarith), neckPotential, realFourSpaceToComplexPair_complexPairToRealFourSpace, e0, hu, hs]
    ring

theorem frameChangeDerivative_comp_of_eq_pullbackPotential [Fact LogAbsDetFDerivPullbackProperties] [Fact CarriesFrameFunctionProperties] [Fact ComplexSecondDerivCalculus] [Fact InverseSqrtProperties] [Fact OrthogonalComplexStructureFacts] {u' : ComplexTwoSpace → ℝ} {un : RealFourSpace → ℝ} {κ σ : ℝ}
    {Φ T : ComplexTwoSpace → ComplexTwoSpace} {z : ComplexTwoSpace} {e : Frame} {f : RealFourSpace → ℝ} (hΦ : IsHolomorphicWithSignAt Φ σ z) (hs : IsSmoothNear u' (Φ z)) (hn : IsSmoothNear un (complexPairToRealFourSpace z))
    (he : ∀ᶠ y in 𝓝 z, un (complexPairToRealFourSpace y) + κ = volumeFormPullback u' Φ y) (hp : complexSecondDeriv (u' ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ z)) ∈ posDefComplexLinearOperators)
    (hc : CarriesFrameFunctionAt (potentialFrame (u' ∘ realFourSpaceToComplexPair)) e (potentialLogVolume (u' ∘ realFourSpaceToComplexPair)) f (realMapOfComplexPairMap T) 1 (complexPairToRealFourSpace (Φ z))) :
    IsSmoothNear (realMapOfComplexPairMap (T ∘ Φ)) (complexPairToRealFourSpace z) ∧ IsOrientedOrthogonalNormalizingIf (frameChangeDerivative (potentialFrame un) e (realMapOfComplexPairMap (T ∘ Φ)) (complexPairToRealFourSpace z)) True ∧
      complexStructureSign (frameChangeDerivative (potentialFrame un) e (realMapOfComplexPairMap (T ∘ Φ)) (complexPairToRealFourSpace z)) = σ := by
  have CA := (Fact.out : CarriesFrameFunctionProperties); have LA := (Fact.out : ComplexSecondDerivCalculus)
  have ce : ContDiff ℝ ∞ realFourSpaceToComplexPair := by
    obtain ⟨L, -, h⟩ := (Fact.out : OrthogonalComplexStructureFacts).exists_continuousLinearEquiv_complexPair
    rw [← h]; exact L.symm.contDiff
  have ct := ce.continuous
  have c1 := CA.potentialFrame_of_holomorphic_pullback (fun y => un (complexPairToRealFourSpace y) + κ) u' Φ σ z hΦ hs he hp
  have rz : realMapOfComplexPairMap Φ (complexPairToRealFourSpace z) = complexPairToRealFourSpace (Φ z) := by simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  have st : IsSmoothNear (u' ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace (Φ z)) := by
    have : ∀ᶠ y in 𝓝 (realFourSpaceToComplexPair (complexPairToRealFourSpace (Φ z))), ContDiffAt ℝ ∞ u' y := by rw [realFourSpaceToComplexPair_complexPairToRealFourSpace]; exact hs
    exact (ct.continuousAt.eventually this).mono fun y hy => hy.comp y ce.contDiffAt
  have c2 := CA.trans c1 (by rw [rz]; exact hc) (by
    rw [rz]
    exact ((((Fact.out : LogAbsDetFDerivPullbackProperties).mem_posDefComplexLinearOperators_iff _ _ st).2 hp).1).mono fun y hy => ((Fact.out : InverseSqrtProperties).isInvertible_invSqrt_of_mem _ hy.1).1)
  rw [← realMapOfComplexPairMap_comp, mul_one] at c2
  have fe : potentialFrame ((fun y => un (complexPairToRealFourSpace y) + κ) ∘ realFourSpaceToComplexPair) (complexPairToRealFourSpace z) = potentialFrame un (complexPairToRealFourSpace z) := by
    have : ((fun y => un (complexPairToRealFourSpace y) + κ) ∘ realFourSpaceToComplexPair) = fun x => un x + (κ + (0 : RealFourSpace →L[ℝ] ℝ) x) := by
      funext x; simp [complexPairToRealFourSpace_realFourSpaceToComplexPair]
    rw [potentialFrame, potentialFrame, this, (LA.complexSecondDeriv_add_sub hn (Eventually.of_forall fun y => by fun_prop)).1, LA.complexSecondDeriv_const_add_linear, add_zero]
  have k := c2.2.self_of_nhds
  simp only [frameChangeDerivative, fe] at k
  exact ⟨c2.1, k.1, k.2.1⟩
end MonopoleEquations.BubbleGluing.NeckCharts
