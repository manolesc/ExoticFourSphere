import MonopoleEquations.NeckMetricEstimates.CoverMapPositivityTransfer
import MonopoleEquations.NeckMetricEstimates.ComplexSymmetricProduct
open scoped ContDiff Topology RealInnerProductSpace
open Set Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BubbleGluing
namespace CoverMap

variable [Fact CoframeSpec] [Fact CoframeComplexSecondDerivCalculus] [Fact ProfileJetBounds]

theorem isUniformlyPositive_iff_of_coverMapCompatible (K : BubblingData) (D D' : HolomorphicFibreData) (b b' : ℂ → ℝ) (φ : ℂ → ℂ) (p : ℝ) (x : RealFourSpace) (a c : ℝ)
    (hN : K.NumericalHypotheses) (h1 : (K.withBaseData D b).IsRegularPoint p 0 x) (h2 : (K.withBaseData D' b').IsRegularPoint p 0 (coverMap φ a x)) (hφ : IsSmoothNear φ (realFourSpaceToComplexPair x).2)
    {A : RealFourSpace →L[ℝ] RealFourSpace} {g : ℂ} (R : CoverMapCompatible K D D' b b' φ a p x A g) :
    (K.withBaseData D b).IsUniformlyPositive p 0 x c ↔ (K.withBaseData D' b').IsUniformlyPositive p 0 (coverMap φ a x) c := by
  obtain ⟨s1, j1, s2, j2⟩ := isSymmetric_commute_complexStructure_of_isRegularPoint K D b p x hN h1
  obtain ⟨s1', j1', s2', j2'⟩ := isSymmetric_commute_complexStructure_of_isRegularPoint K D' b' p (coverMap φ a x) hN h2
  have eHm := mem_posDefComplexLinearOperators_iff_of_inner_comp_eq R.isInvertible R.inner_blendedMetricMatrix_map s1 j1 s1' j1'
  have eHl := mem_posDefComplexLinearOperators_iff_of_inner_comp_eq R.isInvertible R.inner_complexSecondDerivMatrix_map s2 j2 s2' j2'
  have lHm := forall_mul_le_inner_iff_of_inner_comp_eq c R.isInvertible R.inner_blendedMetricMatrix_map R.comparisonForm_map
  have lHl := forall_mul_le_inner_iff_of_inner_comp_eq c R.isInvertible R.inner_complexSecondDerivMatrix_map R.comparisonForm_map
  have eeq : (K.withBaseData D b).widthShiftedCoframe p 0 x = (K.withBaseData D b).coframe 0 x ↔
      (K.withBaseData D' b').widthShiftedCoframe p 0 (coverMap φ a x) = (K.withBaseData D' b').coframe 0 (coverMap φ a x) := by
    constructor
    · intro h; apply eq_of_comp_isInvertible_eq R.fderiv_coverMap_isInvertible; rw [R.widthShiftedCoframe_comp_fderiv, R.coframe_comp_fderiv, h]
    · intro h; apply eq_of_isInvertible_comp_eq R.isInvertible; rw [← R.widthShiftedCoframe_comp_fderiv, ← R.coframe_comp_fderiv, h]
  have ez : (∀ᶠ z : ℝ × RealFourSpace in 𝓝 (p, x), (K.withBaseData D b).interpolationWeight z.1 z.2 = 0) ↔
      ∀ᶠ z : ℝ × RealFourSpace in 𝓝 (p, coverMap φ a x), (K.withBaseData D' b').interpolationWeight z.1 z.2 = 0 := by
    obtain ⟨e, he⟩ := R.fderiv_coverMap_isInvertible
    have hs : HasStrictFDerivAt (coverMap φ a) (e : RealFourSpace →L[ℝ] RealFourSpace) x := by
      rw [he]; exact (contDiffAt_of_isSmoothNear (isSmoothNear_coverMap a hφ)).hasStrictFDerivAt (by simp)
    have hm : map (Prod.map id (coverMap φ a)) (𝓝 (p, x)) = 𝓝 (p, coverMap φ a x) := by
      rw [nhds_prod_eq, nhds_prod_eq, ← Filter.prod_map_map_eq', Filter.map_id, hs.map_nhds_eq_of_equiv]
    have hz : ∀ᶠ z : ℝ × RealFourSpace in 𝓝 (p, x), ∀ q, (K.withBaseData D' b').interpolationWeight q (coverMap φ a z.2) = (K.withBaseData D b).interpolationWeight q z.2 :=
      (continuous_snd.tendsto (p, x)).eventually R.eventually_interpolationWeight_eq
    rw [← hm, Filter.eventually_map]
    constructor
    · intro h
      filter_upwards [h, hz] with z h1 h2
      simp only [Prod.map_fst, Prod.map_snd, id]
      rw [h2]; exact h1
    · intro h
      filter_upwards [h, hz] with z h1 h2
      simp only [Prod.map_fst, Prod.map_snd, id] at h1
      rw [h2] at h1; exact h1
  unfold BubblingData.IsUniformlyPositive
  rw [eHm, lHm, eHl, lHl, eeq, ez]

theorem carriesFrameFunctionAtPoint_of_coverMapCompatible (K : BubblingData) (D D' : HolomorphicFibreData) (b b' : ℂ → ℝ) (φ : ℂ → ℂ) (p : ℝ) (x : RealFourSpace) (a c : ℝ)
    (hN : K.NumericalHypotheses) (h1 : (K.withBaseData D b).IsRegularPoint p 0 x) (h2 : (K.withBaseData D' b').IsRegularPoint p 0 (coverMap φ a x))
    {A : RealFourSpace →L[ℝ] RealFourSpace} {g : ℂ} (R : CoverMapCompatible K D D' b b' φ a p x A g)
    (hL : (K.withBaseData D b).IsUniformlyPositive p 0 x c) (hL' : (K.withBaseData D' b').IsUniformlyPositive p 0 (coverMap φ a x) c) :
    CarriesFrameFunctionAtPoint ((K.withBaseData D b).frame p 0) ((K.withBaseData D' b').frame p 0) ((K.withBaseData D b).logVolumeRatio p 0) ((K.withBaseData D' b').logVolumeRatio p 0) (coverMap φ a) 1 x := by
  have hT := (Fact.out : CoframeSpec)
  have iE := (hT (K.withBaseData D b) p 0 x hN h1).2.1
  have iE' := (hT (K.withBaseData D' b') p 0 (coverMap φ a x) hN h2).2.1
  have dA : 0 < A.det := by rw [R.det_eq_norm_sq]; exact pow_pos (norm_pos_iff.2 R.factor_ne_zero) 2
  have lo := frameOfMetricCalculus_holds.isOrientedOrthogonal_frameChangeDerivative (θ := (K.withBaseData D b).widthShiftedCoframe p 0) (H := (K.withBaseData D b).blendedMetricMatrix p 0)
    (θ' := (K.withBaseData D' b').widthShiftedCoframe p 0) (H' := (K.withBaseData D' b').blendedMetricMatrix p 0) (φ := coverMap φ a) (x := x) A True iE iE'
    hL.1.1 hL'.1.1 R.widthShiftedCoframe_comp_fderiv R.inner_blendedMetricMatrix_map dA (fun _ => ⟨Or.inl R.map_complexStructure, hL.1, hL'.1⟩)
  have hs : FrameChangeSignEqCoframeSign := frameChangeSignEqCoframeSign_holds
  unfold FrameChangeSignEqCoframeSign at hs
  have sg := (hs (θ := (K.withBaseData D b).widthShiftedCoframe p 0) (H := (K.withBaseData D b).blendedMetricMatrix p 0)
    (θ' := (K.withBaseData D' b').widthShiftedCoframe p 0) (H' := (K.withBaseData D' b').blendedMetricMatrix p 0) (φ := coverMap φ a) (x := x) A iE iE'
    hL.1 hL'.1 R.widthShiftedCoframe_comp_fderiv R.inner_blendedMetricMatrix_map).1 R.map_complexStructure
  refine ⟨lo, sg, ?_⟩
  have hze : (K.withBaseData D' b').interpolationWeight p (coverMap φ a x) = (K.withBaseData D b).interpolationWeight p x := R.eventually_interpolationWeight_eq.self_of_nhds p
  simp only [BubblingData.logVolumeRatio, halfLogDetSub, hze]
  rcases hL.2.2 with ⟨hp, -, -⟩ | hz
  · have d1 := det_ne_zero_of_mem_posDefOperators hp.1
    have d2 : ((K.withBaseData D' b').complexSecondDerivMatrix p 0 (coverMap φ a x)).det ≠ 0 := by
      intro h0; apply d1; rw [R.det_complexSecondDerivMatrix_eq, h0, zero_mul]
    have g2 : (‖g‖ ^ 2) ^ 2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.2 R.factor_ne_zero))
    rw [R.det_complexSecondDerivMatrix_eq, R.potential_eq_add_logNorm, R.det_eq_norm_sq, Real.log_mul d2 g2, Real.log_pow, Real.log_pow]
    simp only [logNorm]; push_cast; ring
  · have : (K.withBaseData D b).interpolationWeight p x = 0 := hz.self_of_nhds
    rw [this, zero_mul, zero_mul]

end CoverMap

open CoverMap in
theorem covariantUnderBaseDataChange_holds [Fact CoframeSpec] [Fact CoframeComplexSecondDerivCalculus] [Fact ProfileJetBounds] : CovariantUnderBaseDataChange := by
  intro K D D' b b' φ p x a c hN h1 h2 hc hb Φ
  have h2' := isRegularPoint_coverMap_of_baseMapLift K D' b' φ a p x h2
  obtain ⟨A, g, R⟩ := exists_coverMapCompatible K D D' b b' φ p x a hN h1 h2' hc hb
  have hφ : IsSmoothNear φ (realFourSpaceToComplexPair x).2 := by obtain ⟨_, _, _, _, _, hφ, _⟩ := hc; exact hφ
  have li := isUniformlyPositive_iff_of_coverMapCompatible K D D' b b' φ p x a c hN h1 h2' hφ R
  exact ⟨isSmoothNear_coverMap a hφ, li, fun hL => carriesFrameFunctionAtPoint_of_coverMapCompatible K D D' b b' φ p x a c hN h1 h2' R hL (li.1 hL)⟩

instance instFactCovariantUnderBaseDataChange [Fact CoframeSpec] [Fact CoframeComplexSecondDerivCalculus] [Fact ProfileJetBounds] :
    Fact CovariantUnderBaseDataChange := ⟨covariantUnderBaseDataChange_holds⟩

end MonopoleEquations.BubbleGluing
