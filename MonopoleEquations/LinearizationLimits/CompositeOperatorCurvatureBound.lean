import MonopoleEquations.LinearizationLimits.AdjointConnectionIdentities
import MonopoleEquations.LinearizationLimits.QuaternionStructureConstantBounds
open scoped ContDiff Topology RealInnerProductSpace Quaternion
noncomputable section
namespace MonopoleEquations
open CurvatureIdentityBounds

theorem compositeOperatorCurvatureBound_of_identities [Fact SpinorSecondOrderCurvatureIdentities] [Fact FormSecondOrderCurvatureIdentities] [Fact CurvatureOfInducedConnections] [Fact GaugeConnectionIdentities]
    [Fact ParallelMapProperties] : CompositeOperatorCurvatureBound := by
  intro r s V _ _ _ P _ hP
  have hWS : SpinorSecondOrderCurvatureIdentities := Fact.out
  have hWF : FormSecondOrderCurvatureIdentities := Fact.out
  have hCT : CurvatureOfInducedConnections := Fact.out
  have hGC : GaugeConnectionIdentities := Fact.out
  have hPA : ParallelMapProperties := Fact.out
  set C1 := (1 + 28 + 9 * (‖selfDualComponents ℝ‖ * ‖selfDualComponents (CotangentTensor RealFourSpace)‖) + (∑ a, ‖P.quaternionMul (imaginaryUnits a)‖) * ‖P.infinitesimalAction‖ +
      6 * ‖(InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)‖ +
      27 * imaginaryStructureConstantSum * ‖(InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)‖) with hC1
  set C2 := (1 + ‖P.quaternionMul‖ * quaternionBasisProductBound + 18 * imaginaryUnitNormSum ^ 2 * quaternionBasisProductBound + ‖P.infinitesimalAction‖ +
      4 * ‖(InfinitesimalGaugeAlgebra.bracket : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s)‖) with hC2
  refine ⟨max 1 (max C1 C2), lt_max_of_lt_left one_pos, fun e U A he hA x hx => ⟨fun u hu => ?_, fun i j => ?_⟩⟩
  · obtain ⟨c1, c2, c3⟩ := adjointChiralCodiff_deformation_add_divCovariantDeriv_eq hWS hWF hGC hPA hP he hA hx hu
    simp only [selfDualCurvature_adjointConnection hGC he hA hx] at c2 c3
    have b := norm_le_of_secondOrderIdentity_components P _ (u x) (selfDualFieldStrength e A x) (e.scalarCurvature x) ‖e.curvatureAsTensor x‖ (fun c f => e.curvatureSelfDualBlock x c f) (norm_nonneg _)
      (abs_scalarCurvature_le e x) (fun c f => abs_curvatureSelfDualBlock_le e x c f) c1 c2 c3
    have hS : 0 ≤ (‖selfDualFieldStrength e A x‖ + ‖e.curvatureAsTensor x‖) * ‖u x‖ := by positivity
    have hle : C1 ≤ max 1 (max C1 C2) := le_max_of_le_right (le_max_left _ _)
    have h2 := mul_le_mul_of_nonneg_right hle hS
    calc _ ≤ C1 * (‖selfDualFieldStrength e A x‖ + ‖e.curvatureAsTensor x‖) * ‖u x‖ := b
      _ ≤ _ := by rw [mul_assoc, mul_assoc]; exact h2
  · have hΓ : (adjointConnection A).IsMetricOn U := (hGC.adjointConnection_isMetricOn_and_curvature he hA).1
    have hcP : (P.positiveSpinorConnection e A).IsMetricOn U := (hGC.connections_isMetricOn hP he hA).2.1
    have hSD : ((adjointConnection A).selfDualTensor e).IsMetricOn U := hΓ.selfDualTensor he
    have hS : ((adjointConnection A).orthogonalSum ((adjointConnection A).selfDualTensor e)).IsMetricOn U := hΓ.orthogonalSum hSD
    have eW : curvature e (P.domainFiberConnection e A) x i j = orthogonalSumProd (curvature e (P.positiveSpinorConnection e A) x i j ∘L orthogonalSumFst _ _)
        (curvature e ((adjointConnection A).orthogonalSum ((adjointConnection A).selfDualTensor e)) x i j ∘L orthogonalSumSnd _ _) :=
      hCT.curvature_orthogonalSum he hcP.contDiffOn hS.contDiffOn x hx i j
    have eS : curvature e ((adjointConnection A).orthogonalSum ((adjointConnection A).selfDualTensor e)) x i j =
        orthogonalSumProd (curvature e (adjointConnection A) x i j ∘L orthogonalSumFst _ _) (curvature e ((adjointConnection A).selfDualTensor e) x i j ∘L orthogonalSumSnd _ _) :=
      hCT.curvature_orthogonalSum he hΓ.contDiffOn hSD.contDiffOn x hx i j
    have hcA := (hGC.adjointConnection_isMetricOn_and_curvature he hA).2.2.1 x hx i j
    have b := opNorm_le_of_curvatureAction_components P (curvature e (P.domainFiberConnection e A) x i j) (fieldStrength e A x i j) (e.selfDualCurvatureQuaternion x i j) ‖fieldStrength e A x‖
      ‖e.curvatureAsTensor x‖ (norm_nonneg _) ((PiLp.norm_apply_le _ j).trans (PiLp.norm_apply_le _ i))
      (norm_selfDualCurvatureQuaternion_le e x i j)
      (fun v => by
        rw [eW, orthogonalSumProd_fst, ContinuousLinearMap.comp_apply, orthogonalSumFst_apply,
          (hGC.curvature_eq_infinitesimalAction hP he hA x hx i j).2.1])
      (fun v => by
        rw [eW, orthogonalSumProd_snd, ContinuousLinearMap.comp_apply, orthogonalSumSnd_apply, eS, orthogonalSumProd_fst,
          ContinuousLinearMap.comp_apply, orthogonalSumFst_apply, hcA])
      (fun v a => by
        rw [eW, orthogonalSumProd_snd, ContinuousLinearMap.comp_apply, orthogonalSumSnd_apply, eS, orthogonalSumProd_snd,
          ContinuousLinearMap.comp_apply, orthogonalSumSnd_apply,
          (hWF.curvature_selfDualTensor_eq he hΓ.contDiffOn x hx i j v.snd.snd a).1, hcA])
    refine b.trans ?_
    have hle : C2 ≤ max 1 (max C1 C2) := le_max_of_le_right (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right hle (by positivity)

instance instFactSquareCurvatureIdentity
    [Fact SpinorSecondOrderCurvatureIdentities] [Fact FormSecondOrderCurvatureIdentities] [Fact CurvatureOfInducedConnections] [Fact GaugeConnectionIdentities] [Fact ParallelMapProperties] :
    Fact CompositeOperatorCurvatureBound := ⟨compositeOperatorCurvatureBound_of_identities⟩

end MonopoleEquations
