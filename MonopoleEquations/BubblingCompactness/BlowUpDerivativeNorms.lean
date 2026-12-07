import MonopoleEquations.BubblingCompactness.BlowUpConnectionSmoothness
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlowUpRescaling
variable {r s : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
section
variable [FiniteDimensional ℝ V] [Fact CovariantJetBlowUpScaling] [Fact LeftRightMulIsDoubleCover] [Fact RescalingProperties] [Fact FieldEquationTransitionCovariance]
  [Fact RepresentationBracketIdentities] (P : QuaternionicRepresentation r s V) (hP : P.IsQuaternionicUnitary) (D : LocalConfiguration r s V) (z : RealFourSpace) (lam : ℝ)
  (pq : ℍ × ℍ) (hD : D.IsSmooth) (hez : (D.frame z).IsInvertible) (hlam : 0 < lam) (hp : ‖pq.1‖ = 1)
  (hq : ‖pq.2‖ = 1)
include hP hD hez hlam hp hq

theorem sum_iteratedCovariantDerivNormSq_fieldStrength_blowUp (k : ℕ) (y : RealFourSpace) (hy : y ∈ (D.blowUp P z lam pq).domain) :
    ∑ i, ∑ j, iteratedCovariantDerivNormSq (D.blowUp P z lam pq).frame (adjointConnection (D.blowUp P z lam pq).potential) k
      ((D.blowUp P z lam pq).fieldStrengthComponent i j) y =
      lam ^ (2 * k + 4) * ∑ i, ∑ j, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (D.fieldStrengthComponent i j) (blowUpMap D.frame z lam pq y) := by
  have hok := blowUp_isSmooth P D z lam pq hD hez hlam hp hq
  obtain ⟨hO, -, hN, hON, -⟩ := leftRightMulCLM_norm_det_and_inverse hp hq
  have hT1 : ∀ v : CotangentTensor (InfinitesimalGaugeAlgebra r s), ‖pullbackTensorMap (constFrameChange pq) (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) v‖ = ‖v‖ :=
    norm_cotangentTensorMap_of_isometry hO hN hON (fun v => by simp)
  have hT2 : ∀ v : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s)),
      ‖(lam ^ 2 • pullbackTensorMap (constFrameChange pq) (pullbackTensorMap (constFrameChange pq) (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s))) v‖ =
        lam ^ 2 * ‖v‖ := fun v => by
    rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity),
      norm_cotangentTensorMap_of_isometry hO hN hON hT1]
  have hcomm : ∀ y i v, diagonalConnection (adjointConnection (D.blowUp P z lam pq).potential) y i
      ((lam ^ 2 • pullbackTensorMap (constFrameChange pq) (pullbackTensorMap (constFrameChange pq) (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s))) v) =
      (lam ^ 2 • pullbackTensorMap (constFrameChange pq) (pullbackTensorMap (constFrameChange pq) (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)))
        (diagonalConnection (adjointConnection (D.blowUp P z lam pq).potential) y i v) :=
    fun y i v => by
      simp only [ContinuousLinearMap.smul_apply, map_smul, diagonalConnection]; rw [cotangentTensorMap_diagonalTensorMapCLM_comm]
  have hBC := (Fact.out : CovariantJetBlowUpScaling) (CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) D.frame D.domain (diagonalConnection (adjointConnection D.potential)) (fieldStrength D.frame D.potential)
    z lam (blowUpLinearPart D z pq) (constFrameChange pq) hD.frame_isSmoothOn (contDiffOn_diagonalConnection (adjointConnection_contDiffOn hD.potential_contDiffOn)) (fieldStrength_contDiffOn hD.frame_isSmoothOn hD.potential_contDiffOn)
    hlam (blowUpLinearPart_isInvertible D z hez hp hq) hO
  have hsq : iteratedCovariantDerivNormSq (D.blowUp P z lam pq).frame (fun y i => lam • (diagonalConnection (adjointConnection D.potential)).pullback
      (fun y => z + lam • blowUpLinearPart D z pq y) (fun _ => constFrameChange pq) y i) k
      (fun x => fieldStrength D.frame D.potential (blowUpMap D.frame z lam pq x)) y =
      lam ^ (2 * k) * iteratedCovariantDerivNormSq D.frame (diagonalConnection (adjointConnection D.potential)) k (fieldStrength D.frame D.potential) (blowUpMap D.frame z lam pq y) :=
    (hBC.2 y hy).2.1 k
  have h1 := iteratedCovariantDerivNormSq_diagonalConnection hok.frame_isSmoothOn (adjointConnection_contDiffOn hok.potential_contDiffOn) (fieldStrength_contDiffOn hok.frame_isSmoothOn hok.potential_contDiffOn) k hy
  have h2 := iteratedCovariantDerivNormSq_diagonalConnection hD.frame_isSmoothOn (adjointConnection_contDiffOn hD.potential_contDiffOn) (fieldStrength_contDiffOn hD.frame_isSmoothOn hD.potential_contDiffOn) k
    (show blowUpMap D.frame z lam pq y ∈ D.domain from hy)
  have h3 : iteratedCovariantDerivNormSq (D.blowUp P z lam pq).frame (diagonalConnection (adjointConnection (D.blowUp P z lam pq).potential)) k
      (fieldStrength (D.blowUp P z lam pq).frame (D.blowUp P z lam pq).potential) y =
      iteratedCovariantDerivNormSq (D.blowUp P z lam pq).frame (diagonalConnection (adjointConnection (D.blowUp P z lam pq).potential)) k
      (fun x => (lam ^ 2 • pullbackTensorMap (constFrameChange pq) (pullbackTensorMap (constFrameChange pq) (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)))
        (fieldStrength D.frame D.potential (blowUpMap D.frame z lam pq x))) y :=
    iteratedCovariantDerivNormSq_congr_of_eqOn _ _ hok.frame_isSmoothOn.isOpen (fun x hx => by
      rw [ContinuousLinearMap.smul_apply]
      exact (fieldStrength_blowUp P hP D z lam pq hD hez hlam hp hq x hx).1) k hy
  have h4 := iteratedCovariantDerivNormSq_comp_eq_sq_mul (D.blowUp P z lam pq).frame (diagonalConnection (adjointConnection (D.blowUp P z lam pq).potential))
    (lam ^ 2 • pullbackTensorMap (constFrameChange pq) (pullbackTensorMap (constFrameChange pq) (1 : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s))) (lam ^ 2)
    (by positivity) hT2 hcomm k
    (fun x => fieldStrength D.frame D.potential (blowUpMap D.frame z lam pq x)) y
  change ∑ i, ∑ j, iteratedCovariantDerivNormSq _ _ k (fun x => fieldStrength (D.blowUp P z lam pq).frame (D.blowUp P z lam pq).potential x i j) y =
    lam ^ (2 * k + 4) * ∑ i, ∑ j, iteratedCovariantDerivNormSq D.frame (adjointConnection D.potential) k (fun x => fieldStrength D.frame D.potential x i j)
      (blowUpMap D.frame z lam pq y)
  rw [← h1, ← h2, h3, h4, diagonalConnection_adjointConnection_blowUp, hsq]
  ring

theorem iteratedCovariantDerivNormSq_spinor_blowUp (k : ℕ) (y : RealFourSpace) (hy : y ∈ (D.blowUp P z lam pq).domain) :
    iteratedCovariantDerivNormSq (D.blowUp P z lam pq).frame (P.gaugeConnection (D.blowUp P z lam pq).potential) (k + 1) (D.blowUp P z lam pq).spinor y =
      lam ^ (2 * k + 4) * iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) (k + 1) D.spinor (blowUpMap D.frame z lam pq y) := by
  obtain ⟨hO, -, -, -, -⟩ := leftRightMulCLM_norm_det_and_inverse hp hq
  have hL := (Fact.out : RepresentationBracketIdentities) r s V P hP
  have hqn : ∀ v, ‖P.quaternionMul pq.1 v‖ = ‖v‖ := fun v => by
    have h := ((Fact.out : FieldEquationTransitionCovariance).norm_action_of_mem_unitary hP (constTransition_mem_unitary (r := r) (s := s) hp hq y)).1 v
    simpa [QuaternionicRepresentation.positiveAction, hP.groupAction_one] using h
  have hn : ∀ v, ‖(lam • P.quaternionMul pq.1) v‖ = lam * ‖v‖ := fun v => by
    rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_of_nonneg hlam.le, hqn]
  have hcomm : ∀ y i v, P.gaugeConnection (D.blowUp P z lam pq).potential y i ((lam • P.quaternionMul pq.1) v) =
      (lam • P.quaternionMul pq.1) (P.gaugeConnection (D.blowUp P z lam pq).potential y i v) := fun y i v => by
    have := congrArg (fun T : V →L[ℝ] V => T v) (hL.infinitesimalAction_commute_quaternionMul ((D.blowUp P z lam pq).potential y i) pq.1)
    simp only [ContinuousLinearMap.mul_apply] at this
    simp only [QuaternionicRepresentation.gaugeConnection, ContinuousLinearMap.smul_apply, map_smul, this]
  have hBC := (Fact.out : CovariantJetBlowUpScaling) V D.frame D.domain (P.gaugeConnection D.potential) D.spinor z lam (blowUpLinearPart D z pq) (constFrameChange pq) hD.frame_isSmoothOn
    (gaugeConnection_contDiffOn P hD.potential_contDiffOn) hD.spinor_contDiffOn hlam (blowUpLinearPart_isInvertible D z hez hp hq) hO
  have hsq : iteratedCovariantDerivNormSq (D.blowUp P z lam pq).frame (fun y i => lam • (P.gaugeConnection D.potential).pullback
      (fun y => z + lam • blowUpLinearPart D z pq y) (fun _ => constFrameChange pq) y i) (k + 1)
      (fun x => D.spinor (blowUpMap D.frame z lam pq x)) y =
      lam ^ (2 * (k + 1)) * iteratedCovariantDerivNormSq D.frame (P.gaugeConnection D.potential) (k + 1) D.spinor (blowUpMap D.frame z lam pq y) :=
    (hBC.2 y hy).2.1 (k + 1)
  have h4 := iteratedCovariantDerivNormSq_comp_eq_sq_mul (D.blowUp P z lam pq).frame (P.gaugeConnection (D.blowUp P z lam pq).potential) (lam • P.quaternionMul pq.1) lam
    hlam hn hcomm (k + 1) (fun x => D.spinor (blowUpMap D.frame z lam pq x)) y
  change iteratedCovariantDerivNormSq _ _ (k + 1) (fun x => (lam • P.quaternionMul pq.1) (D.spinor (blowUpMap D.frame z lam pq x))) y = _
  rw [h4, gaugeConnection_blowUp, hsq]
  ring
end

end BlowUpRescaling
end MonopoleEquations
