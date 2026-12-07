import MonopoleEquations.NeckMetricEstimates.CoverMapCoframePrimitive
open scoped ContDiff Topology RealInnerProductSpace
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace CoverMap

variable [Fact CoframeSpec] [Fact CoframeComplexSecondDerivCalculus]

theorem exists_linearMap_intertwining_coverMap (K : BubblingData) (D D' : HolomorphicFibreData) (b b' : ℂ → ℝ) (φ : ℂ → ℂ) (p : ℝ) (x : RealFourSpace) (a : ℝ)
    (hN : K.NumericalHypotheses) (h1 : (K.withBaseData D b).IsRegularPoint p 0 x) (h2 : (K.withBaseData D' b').IsRegularPoint p 0 (coverMap φ a x))
    (hc : CarriesHolomorphicallyAt D D' φ (realFourSpaceToComplexPair x).2) (hb : ∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, b' (φ y) = b y) :
    ∃ (A : RealFourSpace →L[ℝ] RealFourSpace) (g : ℂ), A.IsInvertible ∧ (∀ v, A (complexStructure v) = complexStructure (A v)) ∧ A.det = ‖g‖ ^ 2 ∧
      g ≠ 0 ∧ (∀ w, A (complexPairToRealFourSpace (w, 0)) = complexPairToRealFourSpace (w, 0)) ∧ (∀ v, (realFourSpaceToComplexPair (A v)).2 = g * (realFourSpaceToComplexPair v).2) ∧
      D'.logDensity (φ (realFourSpaceToComplexPair x).2) + 2 * logNorm g = D.logDensity (realFourSpaceToComplexPair x).2 ∧
      (K.withBaseData D' b').coframe 0 (coverMap φ a x) ∘L fderiv ℝ (coverMap φ a) x = A ∘L (K.withBaseData D b).coframe 0 x ∧
      (∀ v w, ⟪(K.withBaseData D' b').complexSecondDerivMatrix p 0 (coverMap φ a x) (A v), A w⟫ = ⟪(K.withBaseData D b).complexSecondDerivMatrix p 0 x v, w⟫) ∧
      ((K.withBaseData D b).complexSecondDerivMatrix p 0 x).det = ((K.withBaseData D' b').complexSecondDerivMatrix p 0 (coverMap φ a x)).det * A.det ^ 2 ∧
      (K.withBaseData D b).potential p 0 x = (K.withBaseData D' b').potential p 0 (coverMap φ a x) + 2 * logNorm g := by
  obtain ⟨G, hh, hG, hG0, hhA, hφ, hrel⟩ := hc
  have hT := (Fact.out : CoframeSpec)
  obtain ⟨⟨ph, hph, hα, hpr⟩, -⟩ := hT (K.withBaseData D b) p 0 x hN h1
  obtain ⟨⟨ph', hph', hα', hpr'⟩, -, -, hu', -⟩ := hT (K.withBaseData D' b') p 0 (coverMap φ a x) hN h2
  have hpr : IsCoordinatePrimitive ((K.withBaseData D b).coframe 0) (coframePrimitive ph D.coord) x := hpr
  have hpr' : IsCoordinatePrimitive ((K.withBaseData D' b').coframe 0) (coframePrimitive ph' D'.coord) (coverMap φ a x) := hpr'
  have hα : ∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, D.phaseDifferential y = fderiv ℝ ph y := hα
  have hα' : ∀ᶠ y in 𝓝 (φ (realFourSpaceToComplexPair x).2), D'.phaseDifferential y = fderiv ℝ ph' y := by
    have := hα'; rw [realFourSpaceToComplexPair_coverMap_snd] at this; exact this
  have hph' : IsSmoothNear ph' (φ (realFourSpaceToComplexPair x).2) := by rw [← realFourSpaceToComplexPair_coverMap_snd φ a x]; exact hph'
  have hD : IsRegularFibreDataAt D (realFourSpaceToComplexPair x).2 := h1.1
  have hcZ : ContinuousAt D.coord (realFourSpaceToComplexPair x).2 := (contDiffAt_of_isSmoothNear hD.1).continuousAt
  have hcφ : ContinuousAt φ (realFourSpaceToComplexPair x).2 := (contDiffAt_of_isSmoothNear hφ).continuousAt
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℂ, ∀ᶠ w in 𝓝 (realFourSpaceToComplexPair x).2, ph' (φ w) = (ph w + hh (D.coord w)) + c0 := by
    refine exists_eventuallyEq_add_const_of_fderiv_eventuallyEq (f := ph' ∘ φ) (g := fun w => ph w + hh (D.coord w)) ?_ ?_ ?_
    · filter_upwards [hφ, hcφ.tendsto.eventually (eventually_isSmoothNear hph')] with w s1 s2 using
        (differentiableAt_of_isSmoothNear s2).comp w (s1.differentiableAt (by simp))
    · filter_upwards [eventually_isSmoothNear hph, eventually_analyticAt_comp_of_continuousAt hcZ hhA, hD.1] with w s1 s2 s3 using
        (differentiableAt_of_isSmoothNear s1).add ((differentiableAt_real_of_analyticAt s2).comp w (s3.differentiableAt (by simp)))
    · filter_upwards [hrel, hcφ.tendsto.eventually hα', hα, hφ, hcφ.tendsto.eventually (eventually_isSmoothNear hph'),
        eventually_isSmoothNear hph, eventually_analyticAt_comp_of_continuousAt hcZ hhA, hD.1] with w r1 r2 r3 s1 s2 s3 s4 s5
      rw [fderiv_comp w (differentiableAt_of_isSmoothNear s2) (s1.differentiableAt (by simp)), ← r2, r1.2.2, r3]
      exact (fderiv_add (f := ph) (g := hh ∘ D.coord) (differentiableAt_of_isSmoothNear s3)
        ((differentiableAt_real_of_analyticAt s4).comp w (s5.differentiableAt (by simp)))).symm
  set T := realMapOfComplexPairMap (triangularCoordChange hh G (c0 + a * Complex.I)) with hTdef
  have ePr : (realFourSpaceToComplexPair (coframePrimitive ph D.coord x)).2 = D.coord (realFourSpaceToComplexPair x).2 := by rw [realFourSpaceToComplexPair_coframePrimitive]
  obtain ⟨sT, nJ, iT, jT, dT, fT, gT⟩ := fderiv_realMap_triangularCoordChange_spec (c0 + a * Complex.I) (p := coframePrimitive ph D.coord x)
    (by rw [ePr]; exact hhA) (by rw [ePr]; exact hG) (by rw [ePr]; exact hG0)
  rw [ePr] at dT gT
  have evT : ∀ᶠ y in 𝓝 x, coframePrimitive ph' D'.coord (coverMap φ a y) = T (coframePrimitive ph D.coord y) := by
    filter_upwards [eventually_comp_realFourSpaceToComplexPair_snd (hc0.and hrel)] with y hy
    apply realFourSpaceToComplexPair_injective
    rw [realFourSpaceToComplexPair_coframePrimitive, hTdef]
    simp only [realMapOfComplexPairMap, Function.comp_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace, realFourSpaceToComplexPair_coframePrimitive, realFourSpaceToComplexPair_coverMap, triangularCoordChange]
    rw [hy.1, hy.2.1]
    refine Prod.ext ?_ rfl
    simp only
    ring
  have hdG : AnalyticAt ℂ (fun q : ℂ × ℂ => deriv G q.2) (realFourSpaceToComplexPair (coframePrimitive ph D.coord x)) := by
    have : AnalyticAt ℂ (deriv G) (realFourSpaceToComplexPair (coframePrimitive ph D.coord x)).2 := by rw [ePr]; exact hG.deriv
    exact this.comp analyticAt_snd
  have hdG0 : (fun q : ℂ × ℂ => deriv G q.2) (realFourSpaceToComplexPair (coframePrimitive ph D.coord x)) ≠ 0 := by
    simp only; rw [ePr]; exact hG0
  obtain ⟨-, -, -, hlog, -⟩ := holomorphicMapCalculus_holds.complexSecondDeriv_of_analyticAt hdG
  obtain ⟨sl, ll⟩ := hlog hdG0
  set r : RealFourSpace → ℝ := fun y => 2 * Real.log ‖deriv G (realFourSpaceToComplexPair y).2‖ with hr
  have sr : IsSmoothNear r (coframePrimitive ph D.coord x) := by
    filter_upwards [sl] with y hy using contDiffAt_const.mul hy
  have lr : complexSecondDeriv r (coframePrimitive ph D.coord x) = 0 := by
    have := complexSecondDerivCalculus_holds.complexSecondDeriv_const_mul (u := fun y => Real.log ‖deriv G (realFourSpaceToComplexPair y).2‖) (x := coframePrimitive ph D.coord x) 2 sl
    rw [hr, this, ll, smul_zero]
  have evu : ∀ᶠ y in 𝓝 x, (K.withBaseData D b).potential p 0 y = (K.withBaseData D' b').potential p 0 (coverMap φ a y) + r (coframePrimitive ph D.coord y) := by
    filter_upwards [eventually_comp_realFourSpaceToComplexPair_snd (hrel.and hb)] with y hy
    have hU := hy.1.2.1
    simp only [logNorm] at hU
    simp only [BubblingData.potential, hr, realFourSpaceToComplexPair_coframePrimitive]
    show D.logDensity (realFourSpaceToComplexPair y).2 + K.potentialPerturbation p (BubblingData.height y, b (realFourSpaceToComplexPair y).2) =
      D'.logDensity (realFourSpaceToComplexPair (coverMap φ a y)).2 + K.potentialPerturbation p (BubblingData.height (coverMap φ a y), b' (realFourSpaceToComplexPair (coverMap φ a y)).2) +
        2 * Real.log ‖deriv G (D.coord (realFourSpaceToComplexPair y).2)‖
    rw [realFourSpaceToComplexPair_coverMap_snd, height_coverMap, hy.2]
    linarith
  obtain ⟨e1, -, e3, e4⟩ := (Fact.out : CoframeComplexSecondDerivCalculus).holomorphic_coord_change hpr hpr' (isSmoothNear_coverMap a hφ) hu' sT nJ iT evT sr lr evu
  refine ⟨fderiv ℝ T (coframePrimitive ph D.coord x), deriv G (D.coord (realFourSpaceToComplexPair x).2), iT, jT, dT, hG0, fT, gT,
    hrel.self_of_nhds.2.1, e1, e3, e4, ?_⟩
  have := evu.self_of_nhds
  rw [this, hr]
  simp only [realFourSpaceToComplexPair_coframePrimitive]
  rfl

end CoverMap
end MonopoleEquations.BubbleGluing
