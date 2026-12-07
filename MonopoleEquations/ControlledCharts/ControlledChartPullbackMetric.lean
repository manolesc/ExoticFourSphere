import MonopoleEquations.ControlledCharts.GluedFrameCarrying
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations
namespace ControlledHolomorphicCharts
open BubbleGluing

theorem realFourSpaceToComplexPair_complexPairToRealFourSpace (z : ℂ × ℂ) : realFourSpaceToComplexPair (complexPairToRealFourSpace z) = z := by
  simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem realFourSpaceToComplexPair_zero : realFourSpaceToComplexPair (0 : RealFourSpace) = 0 := by
  simp [realFourSpaceToComplexPair]; rfl

theorem realMapOfComplexPairMap_zero (Φ : ComplexTwoSpace → ComplexTwoSpace) : realMapOfComplexPairMap Φ 0 = complexPairToRealFourSpace (Φ 0) := by
  simp [realMapOfComplexPairMap, realFourSpaceToComplexPair_zero]

theorem complexPairToRealFourSpace_realFourSpaceToComplexPair (x : RealFourSpace) : complexPairToRealFourSpace (realFourSpaceToComplexPair x) = x := by
  ext i; fin_cases i <;> simp [realFourSpaceToComplexPair, complexPairToRealFourSpace]

theorem realMapOfComplexPairMap_apply (Φ : ComplexTwoSpace → ComplexTwoSpace) (x : RealFourSpace) : realMapOfComplexPairMap Φ x = complexPairToRealFourSpace (Φ (realFourSpaceToComplexPair x)) := rfl

theorem realFourSpaceToComplexPair_realMapOfComplexPairMap (Φ : ComplexTwoSpace → ComplexTwoSpace) (x : RealFourSpace) : realFourSpaceToComplexPair (realMapOfComplexPairMap Φ x) = Φ (realFourSpaceToComplexPair x) := by
  rw [realMapOfComplexPairMap_apply, realFourSpaceToComplexPair_complexPairToRealFourSpace]

theorem inner_complexStructure_left (v w : RealFourSpace) : ⟪complexStructure v, w⟫ = -⟪v, complexStructure w⟫ := by
  have h0 : ∀ v : RealFourSpace, complexStructure v 0 = -v 1 := fun v => by
    simp [complexStructure, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul]
  have h1 : ∀ v : RealFourSpace, complexStructure v 1 = v 0 := fun v => by
    simp [complexStructure, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul]
  have h2 : ∀ v : RealFourSpace, complexStructure v 2 = -v 3 := fun v => by
    simp [complexStructure, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul]
  have h3 : ∀ v : RealFourSpace, complexStructure v 3 = v 2 := fun v => by
    simp [complexStructure, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul]
  simp only [PiLp.inner_apply, Fin.sum_univ_four, h0, h1, h2, h3, RCLike.inner_apply, conj_trivial]
  ring

theorem adjoint_apply_complexStructure_of_commute (A : RealFourSpace →L[ℝ] RealFourSpace) (hA : ∀ v, A (complexStructure v) = complexStructure (A v)) (v : RealFourSpace) :
    ContinuousLinearMap.adjoint A (complexStructure v) = complexStructure (ContinuousLinearMap.adjoint A v) := by
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left, inner_complexStructure_left, inner_complexStructure_left, ← hA,
    ContinuousLinearMap.adjoint_inner_left]

theorem adjointConj_apply (A H : RealFourSpace →L[ℝ] RealFourSpace) (v : RealFourSpace) :
    adjointConj A H v = ContinuousLinearMap.adjoint A (H (A v)) := rfl

theorem inner_adjointConj_apply (A H : RealFourSpace →L[ℝ] RealFourSpace) (v w : RealFourSpace) : ⟪adjointConj A H v, w⟫ = ⟪H (A v), A w⟫ := by
  rw [adjointConj_apply, ContinuousLinearMap.adjoint_inner_left]

theorem adjointConj_mem_posDef_of_isInvertible (A H : RealFourSpace →L[ℝ] RealFourSpace) (hA : A.IsInvertible) (hJ : ∀ v, A (complexStructure v) = complexStructure (A v))
    (hH : H ∈ posDefComplexLinearOperators) : adjointConj A H ∈ posDefComplexLinearOperators := by
  obtain ⟨⟨hs, hp⟩, hHJ⟩ := hH
  refine ⟨⟨fun v w => ?_, fun v hv => ?_⟩, fun v => ?_⟩
  · rw [inner_adjointConj_apply, real_inner_comm (adjointConj A H w) v, inner_adjointConj_apply, hs]
    exact real_inner_comm _ _
  · rw [inner_adjointConj_apply]
    apply hp
    intro h0
    obtain ⟨e, rfl⟩ := hA
    apply hv
    have := congrArg e.symm h0
    simpa using this
  · rw [adjointConj_apply, adjointConj_apply, hJ, hHJ, adjoint_apply_complexStructure_of_commute A hJ]

theorem isInvertible_fderiv_realMap_of_complexDerivDet_ne_zero [Fact LogAbsDetFDerivPullbackProperties] (Φ : ComplexTwoSpace → ComplexTwoSpace) (x : RealFourSpace) (han : AnalyticAt ℂ Φ (realFourSpaceToComplexPair x))
    (hj : complexDerivDet Φ (realFourSpaceToComplexPair x) ≠ 0) : (fderiv ℝ (realMapOfComplexPairMap Φ) x).IsInvertible := by
  have hh : IsHolomorphicWithSignAt Φ 1 (realFourSpaceToComplexPair x) := Or.inl ⟨rfl, han, hj⟩
  have := ((Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothNear_of_isSmoothLocalDiffeomorphAt Φ (realFourSpaceToComplexPair x) ((Fact.out : LogAbsDetFDerivPullbackProperties).isSmoothLocalDiffeomorphAt_of_isHolomorphicWithSignAt Φ 1 (realFourSpaceToComplexPair x) hh).1).2.2
  rwa [complexPairToRealFourSpace_realFourSpaceToComplexPair] at this

theorem isInvertible_inverse {A : RealFourSpace →L[ℝ] RealFourSpace} (h : A.IsInvertible) : A.inverse.IsInvertible := by
  obtain ⟨e, rfl⟩ := h
  rw [ContinuousLinearMap.inverse_equiv]
  exact ContinuousLinearMap.isInvertible_equiv

def pullbackGluedStructureMap (c : ConstantChoice) (L : ℝ) (Φ : ComplexTwoSpace → ComplexTwoSpace) (y : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  (fderiv ℝ (realMapOfComplexPairMap Φ) y).inverse ∘L c.gluedStructureMap L (realMapOfComplexPairMap Φ y) ∘L fderiv ℝ (realMapOfComplexPairMap Φ) y

def pullbackGluedMetricOperator (c : ConstantChoice) (L : ℝ) (Φ : ComplexTwoSpace → ComplexTwoSpace) (y : RealFourSpace) : RealFourSpace →L[ℝ] RealFourSpace :=
  adjointConj (fderiv ℝ (realMapOfComplexPairMap Φ) y) (c.gluedMetricOperator L (realMapOfComplexPairMap Φ y))

theorem isOrientedOrthogonal_frameChange_and_pullback_posDef [Fact LogAbsDetFDerivPullbackProperties] [Fact HolomorphicMapCalculus] [Fact FrameOfMetricCalculus] (c : ConstantChoice) (L : ℝ) (Φ : ComplexTwoSpace → ComplexTwoSpace) (x : RealFourSpace)
    (han : AnalyticAt ℂ Φ (realFourSpaceToComplexPair x)) (hj : complexDerivDet Φ (realFourSpaceToComplexPair x) ≠ 0) (hH : c.gluedMetricOperator L (realMapOfComplexPairMap Φ x) ∈ posDefComplexLinearOperators)
    (hT : (c.gluedStructureMap L (realMapOfComplexPairMap Φ x)).IsInvertible) :
    IsOrientedOrthogonalNormalizingIf (frameChangeDerivative (frameOfMetric (pullbackGluedStructureMap c L Φ) (pullbackGluedMetricOperator c L Φ)) (c.gluedFrame L) (realMapOfComplexPairMap Φ) x) True ∧ pullbackGluedMetricOperator c L Φ x ∈ posDefComplexLinearOperators ∧
      (pullbackGluedStructureMap c L Φ x).IsInvertible := by
  have hA := isInvertible_fderiv_realMap_of_complexDerivDet_ne_zero Φ x han hj
  obtain ⟨-, hJev, -, hdet, -⟩ := (Fact.out : HolomorphicMapCalculus).smooth_complexLinear_realMap_of_analyticAt han
  have hJ : ∀ v, fderiv ℝ (realMapOfComplexPairMap Φ) x (complexStructure v) = complexStructure (fderiv ℝ (realMapOfComplexPairMap Φ) x v) := hJev.self_of_nhds
  have hHP : pullbackGluedMetricOperator c L Φ x ∈ posDefComplexLinearOperators := adjointConj_mem_posDef_of_isInvertible _ _ hA hJ hH
  have hTP : (pullbackGluedStructureMap c L Φ x).IsInvertible := (isInvertible_inverse hA).comp (hT.comp hA)
  refine ⟨?_, hHP, hTP⟩
  have hpos : 0 < (fderiv ℝ (realMapOfComplexPairMap Φ) x).det := by
    rw [hdet]; exact pow_pos (norm_pos_iff.2 hj) 2
  have heq : c.gluedStructureMap L (realMapOfComplexPairMap Φ x) ∘L fderiv ℝ (realMapOfComplexPairMap Φ) x =
      fderiv ℝ (realMapOfComplexPairMap Φ) x ∘L pullbackGluedStructureMap c L Φ x := by
    rw [pullbackGluedStructureMap, ← ContinuousLinearMap.comp_assoc, hA.self_comp_inverse, ContinuousLinearMap.id_comp]
  exact (Fact.out : FrameOfMetricCalculus).isOrientedOrthogonal_frameChangeDerivative (θ := pullbackGluedStructureMap c L Φ) (H := pullbackGluedMetricOperator c L Φ) (θ' := c.gluedStructureMap L) (H' := c.gluedMetricOperator L)
    (fderiv ℝ (realMapOfComplexPairMap Φ) x) True hTP hT hHP.1 hH.1 heq (fun v w => (inner_adjointConj_apply _ _ v w).symm) hpos
    (fun _ => ⟨Or.inl hJ, hHP, hH⟩)

end ControlledHolomorphicCharts
end MonopoleEquations
