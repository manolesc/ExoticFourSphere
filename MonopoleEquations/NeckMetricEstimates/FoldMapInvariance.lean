import MonopoleEquations.NeckMetricEstimates.FoldPrimitive
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FoldReflection
open MonopoleEquations.BubbleGluing

variable {K : BubblingData}

theorem foldPrimitiveFirstCoord_foldMap {p : ℝ} {r : ℂ → ℂ} {w : RealFourSpace} (hb : K.baseData.depth (r (realFourSpaceToComplexPair w).2) = K.baseDepth w) :
    foldPrimitiveFirstCoord K (K.foldMap p r w) = negConjCLM (foldPrimitiveFirstCoord K w) - (K.widthAt p w : ℂ) := by
  have e : K.baseDepth (K.foldMap p r w) = K.baseDepth w := by rw [baseDepth_foldMap, hb]
  simp only [foldPrimitiveFirstCoord, realFourSpaceToComplexPair_foldMap, e, negConjCLM_apply]
  apply Complex.ext <;>
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
      Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, realFourSpaceToComplexPair, BubblingData.oppositeHeight, BubblingData.height] <;> ring

theorem foldPrimitiveSecondCoord_foldMap {p σ : ℝ} {r : ℂ → ℂ} {a : ℂ} {w : RealFourSpace}
    (hz : (K.baseData.baseData σ).coord (r (realFourSpaceToComplexPair w).2) = -conj ((K.baseData.baseData σ).coord (realFourSpaceToComplexPair w).2) + a) :
    foldPrimitiveSecondCoord K σ (K.foldMap p r w) = negConjCLM (foldPrimitiveSecondCoord K σ w) + a := by
  simp only [foldPrimitiveSecondCoord, secondComplexCoord_apply, realFourSpaceToComplexPair_foldMap, hz, negConjCLM_apply]

theorem negConjProdCLM_complexPairToRealFourSpace (z : ℂ × ℂ) : negConjProdCLM (complexPairToRealFourSpace z) = complexPairToRealFourSpace (negConjCLM z.1, negConjCLM z.2) := by
  rw [negConjProdCLM_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace, negConjCLM_apply, negConjCLM_apply]

section
variable [Fact StandingHypothesesConsequences] [Fact ProfileJetBounds] {D : ℝ × ℝ → ℂ} {CB p σ : ℝ} {r : ℂ → ℂ} {a : ℂ}
  (hH : K.StandingHypotheses D CB) (hd : K.baseData.deformationTime ≤ σ) {y : RealFourSpace} (hev : ∀ᶠ w in 𝓝 y, IsFoldZonePoint K p σ r a w)
include hH hd hev

theorem widthAt_comp_foldMap_eventuallyEq : K.widthAt p ∘ K.foldMap p r =ᶠ[𝓝 y] K.widthAt p := by
  filter_upwards [hev] with w hw using widthAt_foldMap (foldZonePointProperties_of_isFoldZonePoint hH hd hw).depth_reflection_eq

theorem shiftedHeight_comp_foldMap_eventuallyEq : K.shiftedHeight ∘ K.foldMap p r =ᶠ[𝓝 y] fun w => K.widthAt p w - K.shiftedHeight w := by
  filter_upwards [hev] with w hw using shiftedHeight_foldMap (foldZonePointProperties_of_isFoldZonePoint hH hd hw).depth_reflection_eq

theorem baseDepth_comp_foldMap_eventuallyEq : K.baseDepth ∘ K.foldMap p r =ᶠ[𝓝 y] K.baseDepth := by
  filter_upwards [hev] with w hw
  simp only [Function.comp_apply, baseDepth_foldMap, (foldZonePointProperties_of_isFoldZonePoint hH hd hw).depth_reflection_eq]

theorem foldPrimitiveFirstCoord_comp_foldMap_eventuallyEq : foldPrimitiveFirstCoord K ∘ K.foldMap p r =ᶠ[𝓝 y] fun w => negConjCLM (foldPrimitiveFirstCoord K w) - (K.widthAt p w : ℂ) := by
  filter_upwards [hev] with w hw using foldPrimitiveFirstCoord_foldMap (foldZonePointProperties_of_isFoldZonePoint hH hd hw).depth_reflection_eq

theorem foldPrimitiveSecondCoord_comp_foldMap_eventuallyEq : foldPrimitiveSecondCoord K σ ∘ K.foldMap p r =ᶠ[𝓝 y] fun w => negConjCLM (foldPrimitiveSecondCoord K σ w) + a := by
  filter_upwards [hev] with w hw using foldPrimitiveSecondCoord_foldMap hw.coord_reflection_eq

theorem eventually_potential_foldMap_eq : ∀ᶠ w in 𝓝 y, K.potential p σ w = K.potential p σ (K.foldMap p r w) + 0 := by
  filter_upwards [hev] with w hw
  have F := foldZonePointProperties_of_isFoldZonePoint hH hd hw
  rw [add_zero, potential_foldMap F.depth_reflection_eq hH.1 σ F.logDensity_reflection_eq F.two_mul_kappa_mul_depth_le_height F.two_mul_kappa_mul_depth_le_oppositeHeight F.widthAt_pos F.baseDepth_nonneg]

theorem eventually_widthAt_eq_of_interpolationWeight_ne_zero (hz : K.interpolationWeight p y ≠ 0) : ∀ᶠ w in 𝓝 y, K.widthAt p w = K.widthAt p y := by
  have hN : K.NumericalHypotheses := hH.1
  have F := foldZonePointProperties_of_isFoldZonePoint hH hd hev.self_of_nhds
  by_cases hp : p ≤ 0
  · refine Filter.Eventually.of_forall fun w => ?_
    simp [BubblingData.widthAt, BubblingData.widthOfDepth, BubblingData.widthExponent, Real.smoothTransition.zero_of_nonpos hp]
  push Not at hp
  have hss : BubblingData.parameterSwitch p = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hk : K.neckCutoff p y = K.depthCutoff (K.baseDepth y) := by
    simp only [BubblingData.neckCutoff, Real.smoothTransition.one_of_one_le F.one_le_height_div_widthAt_div_kappa_sub_one, Real.smoothTransition.one_of_one_le F.one_le_oppositeHeight_div_widthAt_div_kappa_sub_one,
      mul_one]
  have hc : K.depthCutoff (K.baseDepth y) ≠ 1 := by
    intro h1; apply hz; simp only [BubblingData.interpolationWeight, hss, hk, h1]; ring
  obtain ⟨hA, hkp, -, hL1, -⟩ := bounds_of_numericalHypotheses hN
  have hsL : 0 < K.kappa * √K.gluing.depth := by positivity
  have hcase : K.constants.lengthOffset + K.baseDepth y < K.kappa * √K.gluing.depth ∨ K.kappa * K.gluing.depth < K.constants.lengthOffset + K.baseDepth y := by
    by_contra hn
    push Not at hn
    apply hc
    have h1 : smoothStep (Real.log ((K.constants.lengthOffset + K.baseDepth y) / (K.kappa * √K.gluing.depth)) + 1) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      have : 0 ≤ Real.log ((K.constants.lengthOffset + K.baseDepth y) / (K.kappa * √K.gluing.depth)) :=
        Real.log_nonneg (by rw [le_div_iff₀ hsL]; linarith)
      linarith
    have h2 : smoothStep (Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + K.baseDepth y)) + 1) = 1 := by
      apply Real.smoothTransition.one_of_one_le
      have : 0 ≤ Real.log (K.kappa * K.gluing.depth / (K.constants.lengthOffset + K.baseDepth y)) :=
        Real.log_nonneg (by rw [le_div_iff₀ (by linarith [F.baseDepth_nonneg])]; linarith)
      linarith
    simp only [BubblingData.depthCutoff, h1, h2, mul_one]
  have hbc : ContinuousAt K.baseDepth y := (differentiableAt_of_isSmoothNear (isSmoothNear_baseDepth (by rw [secondComplexCoord_apply]; exact F.isRegularPoint.2.1))).continuousAt
  have hPB := (Fact.out : ProfileJetBounds).1 K hN p
  rcases hcase with h | h
  · have hy := (hPB _ _ F.isRegularPoint.2.2.2).2.2.2.2.2 h.le
    filter_upwards [hev, hbc.eventually (gt_mem_nhds (a := K.kappa * √K.gluing.depth - K.constants.lengthOffset) (by linarith))] with w hw hw'
    have hw2 := (hPB _ _ (foldZonePointProperties_of_isFoldZonePoint hH hd hw).isRegularPoint.2.2.2).2.2.2.2.2 (by linarith)
    simp only [BubblingData.widthAt]; rw [hw2, hy]
  · have hy := (hPB _ _ F.isRegularPoint.2.2.2).2.2.2.2.1 (Or.inr h.le)
    filter_upwards [hev, hbc.eventually (lt_mem_nhds (a := K.kappa * K.gluing.depth - K.constants.lengthOffset) (by linarith))] with w hw hw'
    have hw2 := (hPB _ _ (foldZonePointProperties_of_isFoldZonePoint hH hd hw).isRegularPoint.2.2.2).2.2.2.2.1 (Or.inr (by linarith))
    simp only [BubblingData.widthAt]; rw [hw2, hy]

end

end MonopoleEquations.FoldReflection
