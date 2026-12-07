import MonopoleEquations.NeckMetricEstimates.ScaledChart
import MonopoleEquations.NeckMetricEstimates.FrameAndBoundCalculus
import MonopoleEquations.NeckMetricEstimates.ComplexSymmetricProduct
open scoped ContDiff Topology Real RealInnerProductSpace ComplexConjugate
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SmoothParameterDependence
open MonopoleEquations.BubbleGluing

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  rcases z with ⟨a, b⟩
  simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  ext i; fin_cases i <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem realFourSpaceToComplexPair_baseMapLift_snd (φ : ℂ → ℂ) (x : RealFourSpace) : (realFourSpaceToComplexPair (BubblingData.baseMapLift φ x)).2 = φ (realFourSpaceToComplexPair x).2 := by
  simp [BubblingData.baseMapLift, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem height_baseMapLift (φ : ℂ → ℂ) (x : RealFourSpace) : BubblingData.height (BubblingData.baseMapLift φ x) = BubblingData.height x := by
  have : (realFourSpaceToComplexPair (BubblingData.baseMapLift φ x)).1 = (realFourSpaceToComplexPair x).1 := by simp [BubblingData.baseMapLift, realFourSpaceToComplexPair_complexPairToRealFourSpace]
  have h0 : (BubblingData.baseMapLift φ x) 0 = x 0 := by
    have := congrArg Complex.re this; simpa [realFourSpaceToComplexPair] using this
  simp [BubblingData.height, h0]

theorem baseMapLift_id_apply (x : RealFourSpace) : BubblingData.baseMapLift id x = x := by simp [BubblingData.baseMapLift, complexPairToRealFourSpace_realFourSpaceToComplexPair]

theorem baseMapLift_add_complexPairToRealFourSpace_zero (φ : ℂ → ℂ) : (fun y => BubblingData.baseMapLift φ y + complexPairToRealFourSpace (((0:ℝ):ℂ) * Complex.I, 0)) = BubblingData.baseMapLift φ := by
  funext y; simp [complexPairToRealFourSpace]

theorem frame_withBaseData (K : BubblingData) (p σ : ℝ) : (K.withBaseData (K.baseData.baseData σ) K.baseData.depth).frame p 0 = K.frame p σ := rfl
theorem logVolumeRatio_withBaseData (K : BubblingData) (p σ : ℝ) : (K.withBaseData (K.baseData.baseData σ) K.baseData.depth).logVolumeRatio p 0 = K.logVolumeRatio p σ := rfl
theorem isRegularPoint_withBaseData_iff (K : BubblingData) (p σ : ℝ) (x : RealFourSpace) : (K.withBaseData (K.baseData.baseData σ) K.baseData.depth).IsRegularPoint p 0 x ↔ K.IsRegularPoint p σ x := Iff.rfl

theorem height_complexPairToRealFourSpace (w : ℂ × ℂ) : BubblingData.height (complexPairToRealFourSpace w) = -w.1.re := by simp [BubblingData.height, complexPairToRealFourSpace]

theorem realFourSpaceToComplexPair_fst_re (x : RealFourSpace) : (realFourSpaceToComplexPair x).1.re = x 0 := rfl

theorem isRegularPoint_congr {K : BubblingData} {p σ : ℝ} {x y : RealFourSpace} (h2 : (realFourSpaceToComplexPair y).2 = (realFourSpaceToComplexPair x).2) (ha : BubblingData.height y = BubblingData.height x) :
    K.IsRegularPoint p σ y ↔ K.IsRegularPoint p σ x := by
  simp only [BubblingData.IsRegularPoint, BubblingData.baseDepth, h2, ha]

theorem comparisonForm_nonneg (K : BubblingData) (p σ : ℝ) (x v : RealFourSpace) : 0 ≤ K.comparisonForm p σ x v := by
  unfold BubblingData.comparisonForm
  rw [ComplexSymmetricProduct.inner_complexSymmProduct_diag_apply_self]
  positivity

theorem isUniformlyPositive_mono {K : BubblingData} {p σ : ℝ} {x : RealFourSpace} {c c' : ℝ} (h : K.IsUniformlyPositive p σ x c) (hc : c' ≤ c) :
    K.IsUniformlyPositive p σ x c' := by
  refine ⟨h.1, fun v => le_trans (mul_le_mul_of_nonneg_right hc (comparisonForm_nonneg K p σ x v)) (h.2.1 v), ?_⟩
  rcases h.2.2 with h3 | h3
  · exact Or.inl ⟨h3.1, h3.2.1, fun v => le_trans (mul_le_mul_of_nonneg_right hc (comparisonForm_nonneg K p σ x v)) (h3.2.2 v)⟩
  · exact Or.inr h3

theorem carriesFrameFunctionAtPoint_id_trans {e e' e'' : Frame} {f f' f'' : RealFourSpace → ℝ} {x : RealFourSpace} (h1 : CarriesFrameFunctionAtPoint e e' f f' id 1 x)
    (h2 : CarriesFrameFunctionAtPoint e' e'' f' f'' id 1 x) (hi : (e' x).IsInvertible) : CarriesFrameFunctionAtPoint e e'' f f'' id 1 x := by
  have hc : frameChangeDerivative e e'' id x = frameChangeDerivative e' e'' id x ∘L frameChangeDerivative e e' id x := by
    obtain ⟨E, hE⟩ := hi
    ext1 v
    simp only [frameChangeDerivative, fderiv_id, id, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, Frame.coframe]
    rw [← hE]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hc]; exact orthogonalComplexStructureFacts_holds.isOrientedOrthogonalNormalizingIf_comp h2.1 h1.1
  · rw [hc, orthogonalComplexStructureFacts_holds.complexStructureSign_comp h2.1 h1.1, h1.2.1, h2.2.1]; norm_num
  · exact h1.2.2.trans h2.2.2

end MonopoleEquations.SmoothParameterDependence
