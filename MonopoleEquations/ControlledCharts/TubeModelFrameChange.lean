import MonopoleEquations.ControlledCharts.TubeModelComplexCoordinates
open scoped ContDiff Topology Real RealInnerProductSpace
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeModelGluing
open BubbleGluing

variable [Fact OrthogonalComplexStructureFacts] [Fact FrameOfMetricCalculus] [Fact InverseSqrtProperties]

theorem frameChangeDerivative_frameOfMetric_of_adjointConj_mem {u : RealFourSpace → ℝ} {θ' H' : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {φ : RealFourSpace → RealFourSpace} {y : RealFourSpace}
    (hT : (fderiv ℝ φ y).IsInvertible)
    (hθ : θ' (φ y) = complexLinearPart (fderiv ℝ φ y) ∘L (fderiv ℝ φ y).inverse)
    (hθi : (θ' (φ y)).IsInvertible) (hH : H' (φ y) = adjointConj (complexLinearPart (fderiv ℝ φ y)).inverse (complexSecondDeriv u y))
    (hHpos : H' (φ y) ∈ posDefComplexLinearOperators) (hsym : ∀ v w, ⟪complexSecondDeriv u y v, w⟫ = ⟪v, complexSecondDeriv u y w⟫)
    (hJ : ∀ v, complexSecondDeriv u y (complexStructure v) = complexStructure (complexSecondDeriv u y v)) :
    complexSecondDeriv u y ∈ posDefComplexLinearOperators ∧ IsOrientedOrthogonalNormalizingIf (frameChangeDerivative (potentialFrame u) (frameOfMetric θ' H') φ y) True ∧
      complexStructureSign (frameChangeDerivative (potentialFrame u) (frameOfMetric θ' H') φ y) = 1 := by
  set T := fderiv ℝ φ y with hTdef
  set B := complexLinearPart T with hBdef
  have hθT : θ' (φ y) ∘L T = B := by
    rw [hθ, ContinuousLinearMap.comp_assoc, hT.inverse_comp_self, ContinuousLinearMap.comp_id]
  have hB : B.IsInvertible := by rw [← hθT]; exact hθi.comp hT
  have key : ∀ v w, ⟪H' (φ y) (B v), B w⟫ = ⟪complexSecondDeriv u y v, w⟫ := by
    intro v w
    rw [hH]
    simp only [adjointConj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      hB.inverse_apply_self]
  have hpos : complexSecondDeriv u y ∈ posDefComplexLinearOperators := by
    refine ⟨⟨hsym, fun v hv => ?_⟩, hJ⟩
    rw [← key]
    exact hHpos.1.2 _ fun h0 => hv (hB.injective (by rw [h0, map_zero]))
  have hBJ : ∀ v, B (complexStructure v) = complexStructure (B v) := complexLinearPart_apply_complexStructure T
  have hlin : IsOrientedOrthogonalNormalizingIf (frameChangeDerivative (potentialFrame u) (frameOfMetric θ' H') φ y) True := by
    rw [(Fact.out : FrameOfMetricCalculus).potentialFrame_eq_frameOfMetric u]
    refine (Fact.out : FrameOfMetricCalculus).isOrientedOrthogonal_frameChangeDerivative (θ := fun _ => 1) (H := complexSecondDeriv u) B True isInvertible_one hθi hpos.1
      hHpos.1 ?_ key ((Fact.out : OrthogonalComplexStructureFacts).det_pos_of_normalizesComplexStructure hB (Or.inl hBJ)) fun _ => ⟨Or.inl hBJ, hpos, hHpos⟩
    rw [hθT]; ext v; simp
  refine ⟨hpos, hlin, ?_⟩
  have hE := ((Fact.out : FrameOfMetricCalculus).isInvertible_frameOfMetric (θ := θ') (H := H') hθi hHpos.1).1
  have hisq := (Fact.out : InverseSqrtProperties)
  refine complexStructureSign_eq_one_of_comp_eq hlin ((hisq.isInvertible_invSqrt_of_mem _ hHpos.1).1) (hisq.invSqrt_comm_of_comm _ hHpos.1 hHpos.2)
    (G := B ∘L inverseSqrt (complexSecondDeriv u y)) (fun v => by
      simp only [ContinuousLinearMap.comp_apply, hisq.invSqrt_comm_of_comm _ hpos.1 hpos.2, hBJ]) ?_
  have hK : inverseSqrt (H' (φ y)) = θ' (φ y) ∘L frameOfMetric θ' H' (φ y) := by
    simp only [frameOfMetric, ← ContinuousLinearMap.comp_assoc, hθi.self_comp_inverse,
      ContinuousLinearMap.id_comp]
  rw [hK]
  simp only [frameChangeDerivative, Frame.coframe, potentialFrame, ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (frameOfMetric θ' H' (φ y)), hE.self_comp_inverse,
    ContinuousLinearMap.id_comp, ← ContinuousLinearMap.comp_assoc, hθT]

end MonopoleEquations.TubeModelGluing
