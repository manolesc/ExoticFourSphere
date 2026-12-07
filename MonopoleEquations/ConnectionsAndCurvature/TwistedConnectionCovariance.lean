import MonopoleEquations.ConnectionsAndCurvature.LeftMultiplicationQuaternionRepresentation
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
open SelfDualCurrentCovariance

theorem twistedConnectionCovariance [Fact SelfDualCurrentIdentities] [Fact ConnectionTransitionCovariance] [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] [Fact NaturalUnderLocalIsometry]
    [Fact ParallelMapProperties] [Fact CurvatureIdentities] [Fact FieldEquationTransitionCovariance] : TwistedConnectionCovariance := by
  intro r s V _ _ P e e' U U' ψ k A A' f f' Ψ Ψ' c hP hT hN hA' hf' hΨ' hA hfe hΨ
  have hpar := isParallel_twistedConnection_pullback c hP hT hN hf' hfe hA
  refine ⟨hpar, fun x hx => ?_⟩
  obtain ⟨hp, hq, hg⟩ := norm_eq_one_and_mem_unitary_of_isTransition hT hx
  have hNx := hN x hx
  have hθ' := contDiffOn_scaledComplexGradient c hT.isLocalIsometry.target_smoothOn hf'
  have cw' := (Fact.out : SelfDualCurrentIdentities).twistedConnection_isMetricOn_and_curvature hP hT.isLocalIsometry.target_smoothOn hA' hθ'
  have hB := ((Fact.out : NaturalUnderLocalIsometry).covariantDeriv_eq_of_isParallel hT.isLocalIsometry hpar cw'.1.contDiffOn hΨ' hΨ x hx).1
  have hF := (Fact.out : FieldEquationTransitionCovariance).fieldStrength_transition hT hA' hA x hx
  have hK := connectionFormJKPart_eq_cotangentTensorMap_of_isTransition hT hN hx
  have hφ := twistSelfDualCurvature_apply_eq_of_isTransition c hT hN hf' hfe hx
  have hW := fun B => ((Fact.out : SelfDualCurrentIdentities).algebraic_identities (P := P) B (0 : V) hP).2.1
  dsimp only
  rw [hB, hΨ x hx, hF.2.1, hK, hφ, ← hW, ← hW]
  rw [show SpinGaugeMonoid.frameChange k x = leftRightMulCLM (star (k x).1) (star (k x).2.1) from rfl, show SpinGaugeMonoid.gaugePart k x = (k x).2.2 from rfl]
  simp only [QuaternionicRepresentation.positiveAction]
  generalize covariantDeriv e' (P.twistedConnection e' A' (e'.scaledComplexGradient c f')) Ψ' (ψ x) = B'
  generalize Ψ' (ψ x) = v
  generalize e'.connectionFormJKPart (ψ x) = κ'
  generalize selfDualFieldStrength e' A' (ψ x) = F'
  have hU : ∀ w, ‖(P.quaternionMul (k x).1 * P.groupAction (k x).2.2) w‖ = ‖w‖ := fun w => by
    rw [ContinuousLinearMap.mul_apply, hP.norm_quaternionMul, hp, one_mul, hP.norm_groupAction hg]
  have hO : ∀ w, ‖leftRightMulCLM (star (k x).1) (star (k x).2.1) w‖ = ‖w‖ := hT.isLocalIsometry.norm_frameChange_apply x hx
  have hC : ∀ z, ‖ContinuousLinearMap.mulLeftRight ℝ ℍ (k x).1 (star (k x).1) z‖ = ‖z‖ := fun z => by
    rw [ContinuousLinearMap.mulLeftRight_apply, norm_mul, norm_mul, norm_star, hp]; ring
  have hnB := ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap hO hU).1 B'
  have hnK := ((Fact.out : LocalIsometryNaturality).norm_cotangentTensorMap hO hC).1 κ'
  have hT0 : P.selfDualQuadraticForm 0 (pullbackTensorMap (leftRightMulCLM (star (k x).1) (star (k x).2.1)) (P.quaternionMul (k x).1 * P.groupAction (k x).2.2) B') =
      P.selfDualQuadraticForm 0 B' := by
    rw [selfDualQuadraticForm_cotangentTensorMap_of_unitary hP hp hq hg, conjImMatrix_row_zero_bilinear_sum_of_normalizesImagI hNx hp]; rfl
  refine ⟨trivial, hnB, hnK, ?_, ?_, hT0, ?_, by rw [hnB, hT0], trivial, ?_, ?_, ?_, ?_⟩
  · refine PiLp.ext fun i => ?_
    rw [selfDualCurrent_cotangentTensorMap_of_unitary hP hp _ hg, conjImMatrix_row_zero_bilinear_sum_of_normalizesImagI hNx hp]
    simp [cotangentTensorMap_apply, leftRightMulCLM_star_single_apply, QuaternionicRepresentation.selfDualCurrent]
  · refine PiLp.ext fun i => ?_
    rw [PiLp.add_apply, selfDualCurrent_cotangentTensorMap_of_unitary hP hp _ hg, selfDualCurrent_cotangentTensorMap_of_unitary hP hp _ hg, conjImMatrix_rows_one_two_bilinear_sum_of_normalizesImagI hNx hp]
    simp [cotangentTensorMap_apply, leftRightMulCLM_star_single_apply, QuaternionicRepresentation.selfDualCurrent, mul_add, Finset.sum_add_distrib]
  · rw [selfDualQuadraticForm_cotangentTensorMap_of_unitary hP hp hq hg, selfDualQuadraticForm_cotangentTensorMap_of_unitary hP hp hq hg, conjImMatrix_rows_one_two_bilinear_sum_of_normalizesImagI hNx hp]; rfl
  · rw [inner_selfDualTensorMap_adjointAction_momentMap hP _ hg, conjImMatrix_row_zero_bilinear_sum_of_normalizesImagI hNx hp]
  · rw [inner_selfDualTensorMap_adjointAction_momentMap hP _ hg, inner_selfDualTensorMap_adjointAction_momentMap hP _ hg, conjImMatrix_rows_one_two_bilinear_sum_of_normalizesImagI hNx hp]
  · rw [currentDivergenceError_cotangentTensorMap_of_unitary hP hp hq hg, conjImMatrix_row_zero_bilinear_sum_of_normalizesImagI hNx hp]; rfl
  · rw [currentDivergenceError_cotangentTensorMap_of_unitary hP hp hq hg, currentDivergenceError_cotangentTensorMap_of_unitary hP hp hq hg, conjImMatrix_rows_one_two_bilinear_sum_of_normalizesImagI hNx hp]; rfl

instance instFactTwistedConnectionCovariance
    [Fact SelfDualCurrentIdentities] [Fact ConnectionTransitionCovariance] [Fact LocalIsometryNaturality] [Fact LeftRightMulIsDoubleCover] [Fact NaturalUnderLocalIsometry]
    [Fact ParallelMapProperties] [Fact CurvatureIdentities] [Fact FieldEquationTransitionCovariance] : Fact TwistedConnectionCovariance := ⟨twistedConnectionCovariance⟩

end MonopoleEquations
