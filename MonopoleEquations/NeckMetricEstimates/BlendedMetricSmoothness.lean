import MonopoleEquations.NeckMetricEstimates.CoframeSmoothness
import MonopoleEquations.NeckMetricEstimates.ComplexSymmetricProduct
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter
noncomputable section
namespace MonopoleEquations
namespace BlendedMetricSmoothness
open BubbleGluing IsSmoothNearCalculus

theorem isSymmetric_smul_add_smul {A B : RealFourSpace →L[ℝ] RealFourSpace} (hA : ∀ v w, ⟪A v, w⟫ = ⟪v, A w⟫) (hB : ∀ v w, ⟪B v, w⟫ = ⟪v, B w⟫)
    (a b : ℝ) : ∀ v w, ⟪(a • A + b • B) v, w⟫ = ⟪v, (a • A + b • B) w⟫ := by
  intro v w
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, hA, hB]

theorem smul_add_smul_commute_complexStructure {A B : RealFourSpace →L[ℝ] RealFourSpace} (hA : ∀ v, A (complexStructure v) = complexStructure (A v)) (hB : ∀ v, B (complexStructure v) = complexStructure (B v))
    (a b : ℝ) : ∀ v, (a • A + b • B) (complexStructure v) = complexStructure ((a • A + b • B) v) := by
  intro v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hA, hB]
  simp only [← ComplexSymmetricProduct.complexStructureCLM_apply, map_add, map_smul]

variable {K : BubblingData} {p σ : ℝ} {x : RealFourSpace}

section
variable (hN : K.NumericalHypotheses) (hP : K.IsRegularPoint p σ x)
include hN hP

theorem isSmoothNear_complexSecondDerivMatrix [Fact CoframeComplexSecondDerivCalculus] [Fact ProfileJetBounds] : IsSmoothNear (K.complexSecondDerivMatrix p σ) x := by
  have hθ : IsSmoothNear (fun z : ℝ × RealFourSpace => K.coframe σ z.2) ((0 : ℝ), x) :=
    UniformDerivBoundsComposition.isSmoothNear_comp (F := K.coframe σ) (h := Prod.snd) (isSmoothNear_coframe hN hP) (isSmoothNear_of_contDiff contDiff_snd _)
  have hu : IsSmoothNear (fun z : ℝ × RealFourSpace => K.potential p σ z.2) ((0 : ℝ), x) :=
    UniformDerivBoundsComposition.isSmoothNear_comp (F := K.potential p σ) (h := Prod.snd) (isSmoothNear_potential hN hP) (isSmoothNear_of_contDiff contDiff_snd _)
  have h := ((Fact.out : CoframeComplexSecondDerivCalculus).isSmoothNear_parametric hθ hu (coframe_isInvertible hN hP)).1
  exact UniformDerivBoundsComposition.isSmoothNear_comp (h := fun y : RealFourSpace => ((0 : ℝ), y)) h
    (isSmoothNear_of_contDiff (contDiff_const.prodMk contDiff_id) x)

theorem isSmoothNear_neckMetricMatrix [Fact ProfileJetBounds] : IsSmoothNear (K.neckMetricMatrix p σ) x := by
  obtain ⟨L, hL⟩ := complexSecondDerivCalculus_holds.exists_bilinear_complexSymmProduct
  have hMM := isSmoothNear_widthAt hN hP
  have hbe := isSmoothNear_baseDepth hN hP
  have hinv : IsSmoothNear (fun y => (K.widthShiftedCoframe p σ y).inverse) x :=
    UniformDerivBoundsComposition.isSmoothNear_comp (F := fun A : RealFourSpace →L[ℝ] RealFourSpace => A.inverse) (h := K.widthShiftedCoframe p σ)
      (InvertibleOperatorSmoothness.isSmoothNear_inverse (InvertibleOperatorSmoothness.det_ne_zero_of_isInvertible (widthShiftedCoframe_isInvertible hN hP))) (isSmoothNear_widthShiftedCoframe hN hP)
  have hl : IsSmoothNear (fun y => (K.widthCutoff p y • fderiv ℝ (K.widthAt p) y - fderiv ℝ K.shiftedHeight y) ∘L
      (K.widthShiftedCoframe p σ y).inverse) x := by
    filter_upwards [isSmoothNear_widthCutoff hN hP, isSmoothNear_fderiv hMM, isSmoothNear_fderiv (isSmoothNear_shiftedHeight hN hP), hinv] with y h1 h2 h3 h4
    exact ((h1.smul h2).sub h3).clm_comp h4
  have hb : IsSmoothNear (fun y => fderiv ℝ K.baseDepth y ∘L (K.widthShiftedCoframe p σ y).inverse) x := by
    filter_upwards [isSmoothNear_fderiv hbe, hinv] with y h1 h2 using h1.clm_comp h2
  have hs1 : IsSmoothNear (fun y => (K.widthAt p y ^ 2)⁻¹) x :=
    isSmoothNear_inv (by filter_upwards [hMM] with y h using h.pow 2) (pow_ne_zero 2 (widthAt_pos hN hP).ne')
  have hAb : K.constants.lengthOffset + K.baseDepth x ≠ 0 := by
    have := (depth_pos_and_kappa_pos_of_numericalHypotheses K hN).2.2.1; have := hP.2.2.2.2.1; linarith
  have hs2 : IsSmoothNear (fun y => ((K.constants.lengthOffset + K.baseDepth y) ^ 2)⁻¹) x :=
    isSmoothNear_inv (by filter_upwards [hbe] with y h using (contDiffAt_const.add h).pow 2) (pow_ne_zero 2 hAb)
  have e : K.neckMetricMatrix p σ = fun y => (K.widthAt p y ^ 2)⁻¹ •
      L ((K.widthCutoff p y • fderiv ℝ (K.widthAt p) y - fderiv ℝ K.shiftedHeight y) ∘L (K.widthShiftedCoframe p σ y).inverse)
        ((K.widthCutoff p y • fderiv ℝ (K.widthAt p) y - fderiv ℝ K.shiftedHeight y) ∘L (K.widthShiftedCoframe p σ y).inverse) +
      ((K.constants.lengthOffset + K.baseDepth y) ^ 2)⁻¹ • L (fderiv ℝ K.baseDepth y ∘L (K.widthShiftedCoframe p σ y).inverse)
        (fderiv ℝ K.baseDepth y ∘L (K.widthShiftedCoframe p σ y).inverse) := by
    funext y; simp only [hL]; rfl
  rw [e]
  filter_upwards [hs1, isSmoothNear_bilinear hl hl L, hs2, isSmoothNear_bilinear hb hb L] with y h1 h2 h3 h4
  exact (h1.smul h2).add (h3.smul h4)

theorem isSmoothNear_blendedMetricMatrix [Fact CoframeComplexSecondDerivCalculus] [Fact ProfileJetBounds] : IsSmoothNear (K.blendedMetricMatrix p σ) x := by
  have e : K.blendedMetricMatrix p σ = fun y => K.interpolationWeight p y • K.complexSecondDerivMatrix p σ y + (1 - K.interpolationWeight p y) • K.neckMetricMatrix p σ y := rfl
  rw [e]
  filter_upwards [isSmoothNear_interpolationWeight hN hP, isSmoothNear_complexSecondDerivMatrix hN hP, isSmoothNear_neckMetricMatrix hN hP] with y h1 h2 h3
  exact (h1.smul h2).add ((contDiffAt_const.sub h1).smul h3)

theorem blendedMetricMatrix_isSymmetric_and_complexLinear [Fact CoframeComplexSecondDerivCalculus] [Fact ProfileJetBounds] : (∀ v w, ⟪K.blendedMetricMatrix p σ x v, w⟫ = ⟪v, K.blendedMetricMatrix p σ x w⟫) ∧
    ∀ v, K.blendedMetricMatrix p σ x (complexStructure v) = complexStructure (K.blendedMetricMatrix p σ x v) := by
  obtain ⟨ph, -, -, hpr⟩ := exists_isCoordinatePrimitive_coframe hN hP
  have hl := (Fact.out : CoframeComplexSecondDerivCalculus).selfAdjoint_and_comm_complexStructure hpr (isSmoothNear_potential hN hP)
  have hM := complexSymmProductProperties_holds.selfAdjoint_comm_symm
  have hN1 : (∀ v w, ⟪K.neckMetricMatrix p σ x v, w⟫ = ⟪v, K.neckMetricMatrix p σ x w⟫) ∧ ∀ v, K.neckMetricMatrix p σ x (complexStructure v) = complexStructure (K.neckMetricMatrix p σ x v) := by
    simp only [BubblingData.neckMetricMatrix]
    exact ⟨isSymmetric_smul_add_smul (hM _ _).1 (hM _ _).1 _ _, smul_add_smul_commute_complexStructure (hM _ _).2.1 (hM _ _).2.1 _ _⟩
  exact ⟨isSymmetric_smul_add_smul hl.1 hN1.1 _ _, smul_add_smul_commute_complexStructure hl.2 hN1.2 _ _⟩

end
end BlendedMetricSmoothness

open BlendedMetricSmoothness in
theorem coframeSpec_of_profileJetBounds [Fact CoframeComplexSecondDerivCalculus] [Fact BubbleGluing.ProfileJetBounds] : BubbleGluing.CoframeSpec := by
  intro K p σ x hN hP
  exact ⟨exists_isCoordinatePrimitive_coframe hN hP, widthShiftedCoframe_isInvertible hN hP, det_widthShiftedCoframe hN hP, isSmoothNear_potential hN hP, isSmoothNear_widthShiftedCoframe hN hP, isSmoothNear_blendedMetricMatrix hN hP, eventually_isRegularPoint_of_isAdmissibleHeightDepth hP,
    interpolationWeight_nonneg_and_le_one.1, interpolationWeight_nonneg_and_le_one.2, (blendedMetricMatrix_isSymmetric_and_complexLinear hN hP).1, (blendedMetricMatrix_isSymmetric_and_complexLinear hN hP).2⟩

instance instFactCoframeSpec [Fact CoframeComplexSecondDerivCalculus] [Fact BubbleGluing.ProfileJetBounds] : Fact BubbleGluing.CoframeSpec :=
  ⟨coframeSpec_of_profileJetBounds⟩

end MonopoleEquations
