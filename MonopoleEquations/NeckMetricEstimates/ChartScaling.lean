import MonopoleEquations.NeckMetricEstimates.ScaledChart
import MonopoleEquations.NeckMetricEstimates.FrameAndBoundCalculus
import MonopoleEquations.NeckMetricEstimates.FrameRelatedGerms
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.SeamChartEstimates
open BubbleGluing

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem complexPairToRealFourSpace_zero : complexPairToRealFourSpace ((0 : ℂ), (0 : ℂ)) = 0 := by
  ext i; fin_cases i <;> simp [complexPairToRealFourSpace]

theorem realMatrixActionCLM_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (v : RealFourSpace) :
    realMatrixActionCLM A v = WithLp.toLp 2 ![A 0 0 * v 0 + A 0 1 * v 2, A 0 0 * v 1 + A 0 1 * v 3,
      A 1 0 * v 0 + A 1 1 * v 2, A 1 0 * v 1 + A 1 1 * v 3] := by
  ext i; fin_cases i <;> simp [realMatrixActionCLM]

theorem inner_realMatrixActionCLM_diagonal_left_eq_right (a b : ℝ) (v w : RealFourSpace) : ⟪realMatrixActionCLM !![a, 0; 0, b] v, w⟫ = ⟪v, realMatrixActionCLM !![a, 0; 0, b] w⟫ := by
  simp only [realMatrixActionCLM_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_four]; ring

theorem realMatrixActionCLM_diagonal_comp_inv (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    realMatrixActionCLM !![a, 0; 0, b] ∘L realMatrixActionCLM !![a⁻¹, 0; 0, b⁻¹] = 1 := by
  ext v i; fin_cases i <;> simp [realMatrixActionCLM_apply, ha, hb]

theorem baseMapLift_add_zero_shift (ψ : ℂ → ℂ) :
    (fun y => BubblingData.baseMapLift ψ y + complexPairToRealFourSpace (((0 : ℝ) : ℂ) * Complex.I, 0)) = BubblingData.baseMapLift ψ := by
  funext y; simp [complexPairToRealFourSpace_zero]

theorem height_baseMapLift (ψ : ℂ → ℂ) (x : RealFourSpace) : BubblingData.height (BubblingData.baseMapLift ψ x) = BubblingData.height x := by
  simp [BubblingData.height, BubblingData.baseMapLift, complexPairToRealFourSpace, realFourSpaceToComplexPair]

theorem realFourSpaceToComplexPair_snd_baseMapLift (ψ : ℂ → ℂ) (x : RealFourSpace) : (realFourSpaceToComplexPair (BubblingData.baseMapLift ψ x)).2 = ψ (realFourSpaceToComplexPair x).2 := by
  simp [BubblingData.baseMapLift, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem baseDepth_withBaseData (K : BubblingData) (D : HolomorphicFibreData) (ψ : ℂ → ℂ) (x : RealFourSpace) :
    (K.withBaseData D (K.baseData.depth ∘ ψ)).baseDepth x = K.baseDepth (BubblingData.baseMapLift ψ x) := by
  simp [BubblingData.baseDepth, BubblingData.withBaseData, realFourSpaceToComplexPair_snd_baseMapLift]

theorem interpolationWeight_withBaseData (K : BubblingData) (D : HolomorphicFibreData) (ψ : ℂ → ℂ) (p : ℝ) (x : RealFourSpace) :
    (K.withBaseData D (K.baseData.depth ∘ ψ)).interpolationWeight p x = K.interpolationWeight p (BubblingData.baseMapLift ψ x) := by
  have h1 := baseDepth_withBaseData K D ψ x
  have h2 := height_baseMapLift ψ x
  simp only [BubblingData.interpolationWeight, BubblingData.neckCutoff, BubblingData.oppositeHeight, BubblingData.widthAt, BubblingData.depthCutoff, h1, h2]
  rfl

theorem blendedMetricMatrix_eq_of_interpolationWeight_eq_one (K : BubblingData) (p σ : ℝ) (x : RealFourSpace) (h : K.interpolationWeight p x = 1) : K.blendedMetricMatrix p σ x = K.complexSecondDerivMatrix p σ x := by
  simp [BubblingData.blendedMetricMatrix, h]

theorem logVolumeRatio_eq_of_interpolationWeight_eq_one (K : BubblingData) (p σ : ℝ) (x : RealFourSpace) (h : K.interpolationWeight p x = 1) :
    K.logVolumeRatio p σ x = halfLogDetSub (K.complexSecondDerivMatrix p σ) (K.potential p σ) x := by
  simp [BubblingData.logVolumeRatio, h]

namespace ChartScaling
variable (I : ScaledChart)

theorem scaling_comp_scalingInv (hr : I.scale ≠ 0) (ha : I.centerHeight ≠ 0) : I.scaling ∘L I.scalingInv = 1 := by
  simp only [ScaledChart.scaling, ScaledChart.scalingInv]
  rw [realMatrixActionCLM_diagonal_comp_inv _ _ (mul_ne_zero hr ha) hr]

theorem inner_scaling_left_eq_right (v w : RealFourSpace) : ⟪I.scaling v, w⟫ = ⟪v, I.scaling w⟫ := inner_realMatrixActionCLM_diagonal_left_eq_right _ _ v w

theorem scaling_complexStructure (v : RealFourSpace) : I.scaling (complexStructure v) = complexStructure (I.scaling v) := ((multiplicityCalculus.realMatrixActionCLM_spec _ 1).1 v)

theorem det_scaling : I.scaling.det = (I.scale * I.centerHeight * I.scale) ^ 2 := by
  rw [ScaledChart.scaling, (multiplicityCalculus.realMatrixActionCLM_spec _ 1).2.1]; simp [Matrix.det_fin_two]

theorem det_scaling_pos (hr : I.scale ≠ 0) (ha : I.centerHeight ≠ 0) : 0 < I.scaling.det := by
  rw [det_scaling]; positivity

theorem isInvertible_scalingInv (hr : I.scale ≠ 0) (ha : I.centerHeight ≠ 0) : I.scalingInv.IsInvertible := by
  apply (multiplicityCalculus.realMatrixActionCLM_spec _ 1).2.2.2.2.1; simp [Matrix.det_fin_two, hr, ha]

end ChartScaling

end MonopoleEquations.SeamChartEstimates
