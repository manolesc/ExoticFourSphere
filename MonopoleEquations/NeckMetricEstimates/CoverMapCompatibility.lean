import MonopoleEquations.NeckMetricEstimates.CoverMapDifferentiability
open scoped ContDiff Topology RealInnerProductSpace
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace CoverMap

theorem withBaseData_constants (K : BubblingData) (D : HolomorphicFibreData) (b : ℂ → ℝ) : (K.withBaseData D b).constants = K.constants := rfl
theorem withBaseData_gluing (K : BubblingData) (D : HolomorphicFibreData) (b : ℂ → ℝ) : (K.withBaseData D b).gluing = K.gluing := rfl
theorem withBaseData_kappa (K : BubblingData) (D : HolomorphicFibreData) (b : ℂ → ℝ) : (K.withBaseData D b).kappa = K.kappa := rfl
theorem withBaseData_baseData_apply (K : BubblingData) (D : HolomorphicFibreData) (b : ℂ → ℝ) (σ : ℝ) : (K.withBaseData D b).baseData.baseData σ = D := rfl

theorem exp_two_mul_logNorm {t : ℂ} (ht : t ≠ 0) : Real.exp (2 * logNorm t) = ‖t‖ ^ 2 := by
  have h : 0 < ‖t‖ := norm_pos_iff.2 ht
  rw [logNorm, show 2 * Real.log ‖t‖ = Real.log ‖t‖ + Real.log ‖t‖ by ring, Real.exp_add, Real.exp_log h]
  ring

structure CoverMapCompatible (K : BubblingData) (D D' : HolomorphicFibreData) (b b' : ℂ → ℝ) (φ : ℂ → ℂ) (a p : ℝ) (x : RealFourSpace)
    (A : RealFourSpace →L[ℝ] RealFourSpace) (g : ℂ) : Prop where
  isInvertible : A.IsInvertible
  map_complexStructure : ∀ v, A (complexStructure v) = complexStructure (A v)
  det_eq_norm_sq : A.det = ‖g‖ ^ 2
  factor_ne_zero : g ≠ 0
  fderiv_coverMap_isInvertible : (fderiv ℝ (coverMap φ a) x).IsInvertible
  coframe_comp_fderiv : (K.withBaseData D' b').coframe 0 (coverMap φ a x) ∘L fderiv ℝ (coverMap φ a) x = A ∘L (K.withBaseData D b).coframe 0 x
  widthShiftedCoframe_comp_fderiv : (K.withBaseData D' b').widthShiftedCoframe p 0 (coverMap φ a x) ∘L fderiv ℝ (coverMap φ a) x = A ∘L (K.withBaseData D b).widthShiftedCoframe p 0 x
  inner_complexSecondDerivMatrix_map : ∀ v w, ⟪(K.withBaseData D' b').complexSecondDerivMatrix p 0 (coverMap φ a x) (A v), A w⟫ = ⟪(K.withBaseData D b).complexSecondDerivMatrix p 0 x v, w⟫
  det_complexSecondDerivMatrix_eq : ((K.withBaseData D b).complexSecondDerivMatrix p 0 x).det = ((K.withBaseData D' b').complexSecondDerivMatrix p 0 (coverMap φ a x)).det * A.det ^ 2
  potential_eq_add_logNorm : (K.withBaseData D b).potential p 0 x = (K.withBaseData D' b').potential p 0 (coverMap φ a x) + 2 * logNorm g
  inner_neckMetricMatrix_map_eq : ∀ v w, ⟪(K.withBaseData D' b').neckMetricMatrix p 0 (coverMap φ a x) (A v), A w⟫ = ⟪(K.withBaseData D b).neckMetricMatrix p 0 x v, w⟫
  inner_blendedMetricMatrix_map : ∀ v w, ⟪(K.withBaseData D' b').blendedMetricMatrix p 0 (coverMap φ a x) (A v), A w⟫ = ⟪(K.withBaseData D b).blendedMetricMatrix p 0 x v, w⟫
  comparisonForm_map : ∀ v, (K.withBaseData D' b').comparisonForm p 0 (coverMap φ a x) (A v) = (K.withBaseData D b).comparisonForm p 0 x v
  eventually_interpolationWeight_eq : ∀ᶠ y in 𝓝 x, ∀ q, (K.withBaseData D' b').interpolationWeight q (coverMap φ a y) = (K.withBaseData D b).interpolationWeight q y

variable [Fact CoframeSpec] [Fact CoframeComplexSecondDerivCalculus] [Fact ProfileJetBounds] [Fact ComplexSymmProductProperties]

theorem exists_coverMapCompatible (K : BubblingData) (D D' : HolomorphicFibreData) (b b' : ℂ → ℝ) (φ : ℂ → ℂ) (p : ℝ) (x : RealFourSpace) (a : ℝ)
    (hN : K.NumericalHypotheses) (h1 : (K.withBaseData D b).IsRegularPoint p 0 x) (h2 : (K.withBaseData D' b').IsRegularPoint p 0 (coverMap φ a x))
    (hc : CarriesHolomorphicallyAt D D' φ (realFourSpaceToComplexPair x).2) (hb : ∀ᶠ y in 𝓝 (realFourSpaceToComplexPair x).2, b' (φ y) = b y) :
    ∃ A g, CoverMapCompatible K D D' b b' φ a p x A g := by
  obtain ⟨A, g, iA, jA, dA, g0, fA, gA, hU, eth, eHl, edet, eu⟩ := exists_linearMap_intertwining_coverMap K D D' b b' φ p x a hN h1 h2 hc hb
  have hD' : IsRegularFibreDataAt D' (φ (realFourSpaceToComplexPair x).2) := by have := h2.1; rw [realFourSpaceToComplexPair_coverMap_snd] at this; exact this
  have iφ := isInvertible_fderiv_of_carriesHolomorphicallyAt h1.1 hD' hc
  obtain ⟨G, hh, -, -, -, hφ, -⟩ := hc
  have dP := hasFDerivAt_coverMap a (differentiableAt_of_isSmoothNear hφ)
  have iΦ : (fderiv ℝ (coverMap φ a) x).IsInvertible := by rw [dP.fderiv]; exact fderivCoverMap_isInvertible iφ
  have evi : ∀ᶠ y in 𝓝 x, ∀ q, (K.withBaseData D' b').baseDepth (coverMap φ a y) = (K.withBaseData D b).baseDepth y ∧
      (K.withBaseData D' b').widthAt q (coverMap φ a y) = (K.withBaseData D b).widthAt q y ∧ (K.withBaseData D' b').shiftedHeight (coverMap φ a y) = (K.withBaseData D b).shiftedHeight y ∧
      (K.withBaseData D' b').widthCutoff q (coverMap φ a y) = (K.withBaseData D b).widthCutoff q y ∧ (K.withBaseData D' b').interpolationWeight q (coverMap φ a y) = (K.withBaseData D b).interpolationWeight q y := by
    filter_upwards [eventually_comp_realFourSpaceToComplexPair_snd hb] with y hy q
    exact scalars_withBaseData_eq_of_height_eq K D D' b b' (height_coverMap φ a y) (by rw [realFourSpaceToComplexPair_coverMap_snd]; exact hy) q
  obtain ⟨hbe, hMM, -, hmu, -⟩ := evi.self_of_nhds p
  have dMM := fderiv_comp_fderiv_eq_of_eventually_comp_eq (differentiableAt_widthAt K D' b' p _ hN h2) dP.differentiableAt (evi.mono fun y hy => (hy p).2.1)
  have dXX := fderiv_comp_fderiv_eq_of_eventually_comp_eq (differentiableAt_shiftedHeight K D' b' p _ h2) dP.differentiableAt (evi.mono fun y hy => (hy p).2.2.1)
  have dbe := fderiv_comp_fderiv_eq_of_eventually_comp_eq (differentiableAt_baseDepth K D' b' p _ h2) dP.differentiableAt (evi.mono fun y hy => (hy p).1)
  have dah := fderiv_comp_fderiv_eq_of_eventually_comp_eq (differentiableAt_height _) dP.differentiableAt (Filter.Eventually.of_forall (height_coverMap φ a))
  have hT := (Fact.out : CoframeSpec)
  have iE := (hT (K.withBaseData D b) p 0 x hN h1).2.1
  have iE' := (hT (K.withBaseData D' b') p 0 (coverMap φ a x) hN h2).2.1
  have eeta : (K.withBaseData D' b').widthShiftedCoframe p 0 (coverMap φ a x) ∘L fderiv ℝ (coverMap φ a) x = A ∘L (K.withBaseData D b).widthShiftedCoframe p 0 x := by
    simp only [BubblingData.widthShiftedCoframe, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, eth, ofComplexCoords_zero_comp, comp_ofComplexCoords_zero_of_apply_fst_eq fA,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.smul_comp, dMM, hmu]
  have hl : ∀ (l1 l2 : RealFourSpace →L[ℝ] ℝ), l1 ∘L fderiv ℝ (coverMap φ a) x = l2 →
      (l1 ∘L ((K.withBaseData D' b').widthShiftedCoframe p 0 (coverMap φ a x)).inverse) ∘L A = l2 ∘L ((K.withBaseData D b).widthShiftedCoframe p 0 x).inverse := by
    intro l1 l2 h
    rw [ContinuousLinearMap.comp_assoc, inverse_comp_eq_comp_inverse_of_comp_eq iE iE' eeta, ← ContinuousLinearMap.comp_assoc, h]
  have nA : NormalizesComplexStructure A := Or.inl jA
  have pull := (Fact.out : ComplexSymmProductProperties).inner_map_eq_comp
  have eom : ((K.withBaseData D' b').widthCutoff p (coverMap φ a x) • fderiv ℝ ((K.withBaseData D' b').widthAt p) (coverMap φ a x) -
      fderiv ℝ (K.withBaseData D' b').shiftedHeight (coverMap φ a x)) ∘L fderiv ℝ (coverMap φ a) x =
      (K.withBaseData D b).widthCutoff p x • fderiv ℝ ((K.withBaseData D b).widthAt p) x - fderiv ℝ (K.withBaseData D b).shiftedHeight x := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp, dMM, dXX, hmu]
  have eHN : ∀ v w, ⟪(K.withBaseData D' b').neckMetricMatrix p 0 (coverMap φ a x) (A v), A w⟫ = ⟪(K.withBaseData D b).neckMetricMatrix p 0 x v, w⟫ := by
    intro v w
    simp only [BubblingData.neckMetricMatrix, add_apply, smul_apply, inner_add_left,
      real_inner_smul_left, pull _ _ A nA, hl _ _ eom, hl _ _ dbe, hMM, hbe, withBaseData_constants]
  have hze := (evi.self_of_nhds p).2.2.2.2
  have eHm : ∀ v w, ⟪(K.withBaseData D' b').blendedMetricMatrix p 0 (coverMap φ a x) (A v), A w⟫ = ⟪(K.withBaseData D b).blendedMetricMatrix p 0 x v, w⟫ := by
    intro v w
    simp only [BubblingData.blendedMetricMatrix, add_apply, smul_apply, inner_add_left, real_inner_smul_left, hze]
    rw [eHl v w, eHN v w]
  have ecmp : ∀ v, (K.withBaseData D' b').comparisonForm p 0 (coverMap φ a x) (A v) = (K.withBaseData D b).comparisonForm p 0 x v := by
    intro v
    have hU' : Real.exp (D'.logDensity (φ (realFourSpaceToComplexPair x).2)) * ‖g‖ ^ 2 = Real.exp (D.logDensity (realFourSpaceToComplexPair x).2) := by
      rw [← exp_two_mul_logNorm g0, ← Real.exp_add, hU]
    simp only [BubblingData.comparisonForm, pull _ _ A nA, hl _ _ dah, height_coverMap, withBaseData_baseData_apply, realFourSpaceToComplexPair_coverMap_snd, secondComplexCoord_apply, gA, norm_mul, mul_pow]
    rw [← hU']; ring
  exact ⟨A, g, ⟨iA, jA, dA, g0, iΦ, eth, eeta, eHl, edet, eu, eHN, eHm, ecmp,
    evi.mono fun y hy q => (hy q).2.2.2.2⟩⟩

end CoverMap
end MonopoleEquations.BubbleGluing
