import MonopoleEquations.NeckSplicingLimits.IteratedCovariantDerivScaling
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Set
noncomputable section
namespace MonopoleEquations
open ScaledFrameOperators

theorem rescalingNaturality [Fact CovariantJetBlowUpScaling] [Fact LeftRightMulIsDoubleCover] [Fact DeformationOperatorCovariant] [Fact FiberActionProperties] [Fact DeformationOperatorIsCovariantFirstOrder]
    [Fact ParallelMapProperties] [Fact LocalIsometryNaturality] [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] : RescalingNaturality := by
  intro r s V _ _ _ P τ hP e U O A z lam pq g he hA hez hlam hp hq hO hm hg
  intro e' A' k ψ
  have hT : IsTransition e' O (scaledFrame lam e) U ψ k := isTransition_rescaledFrame he hez hlam hp hq hO hm hg
  have hAeq : A' = transitionPotential e' ψ k (lam • A) := gaugeTransform_rescaledPotential_eq_transitionPotential e A z lam pq g
  have hlA : ContDiffOn ℝ ∞ (lam • A) U := hA.const_smul lam
  have hA'x : ∀ x ∈ O, A' x = transitionPotential e' ψ k (lam • A) x := fun x _ => by rw [hAeq]
  have hTE := (Fact.out : FieldEquationTransitionCovariance)
  have hW := (Fact.out : DeformationOperatorCovariant) r s V P τ hP e' (scaledFrame lam e) O U ψ k A' (lam • A) hT hlA hA'x
  have he' : e'.IsSmoothOn O := rescaledFrame_isSmoothOn he hez hlam hp hq hO hm
  refine ⟨he', ?_, frameLeftRightMulConj_isInvertible hez hp hq, abs_det_frameLeftRightMulConj_mul_volumeDensity_eq_one hez hp hq, fun y hy => ?_⟩
  · rw [hAeq]; exact (Fact.out : ConnectionTransitionCovariance).contDiffOn_transitionPotential hT hlA
  have hψy : ψ y ∈ U := hm hy
  have hf := hTE.fieldStrength_transition hT hlA hA'x y hy
  have hl2 : ‖lam ^ 2‖ = lam ^ 2 := Real.norm_of_nonneg (by positivity)
  refine ⟨mk_mem_unitary_spinGaugeMonoid hp hq (hg.mem_unitary y hy), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hB := ((Fact.out : CovariantJetBlowUpScaling) ℝ e U 0 0 z lam (frameLeftRightMulConj e z pq) (constantFrameChange pq) he contDiffOn_const
      contDiffOn_const hlam (frameLeftRightMulConj_isInvertible hez hp hq) (leftRightMulCLM_isometry_and_star_inverse_of_norm_eq_one hp hq).1).2 y hψy
    exact hB.2.2.2.2
  · rw [hf.2.2.2.2.2.2, fieldStrength_scaledFrame_smul hlam.ne', norm_smul, hl2]
  · rw [hf.2.2.2.2.2.1, antiSelfDualFieldStrength_scaledFrame_smul hlam.ne', norm_smul, hl2]
  · exact coordinatePotential_gaugeTransform_eq_flat e' y (he'.isInvertible y hy) g (rescaledPotential e A z lam pq) _
      (affinePullback_coordinatePotential_eq_rescaledPotential A hez hp hq (he.isInvertible _ hψy))
  · intro χ hχ
    rw [(hW.2.2.2 χ hχ y hy), adjointChiralCodiffOperator_scaledFrame_smul hlam.ne', map_smul]
  · intro χ hχ
    have h := (hTE.chiralOperator_transition (Φ := fun x => P.groupAction (g x) (P.quaternionMul pq.2 (χ (ψ x)))) hP hT hlA hχ hA'x).2
      (fun x _ => by
        show _ = (P.quaternionMul pq.2 * P.groupAction (g x)) (χ (ψ x))
        rw [← hP.groupAction_commute_quaternionMul]; rfl) y hy
    rw [h, chiralOperatorAdjoint_scaledFrame_smul hlam.ne', map_smul]
  · intro u hu m
    exact iteratedCovariantDerivNormSq_rescaled_eq_pow_mul P τ hP he hA hez hlam hp hq hO hm hg u hu m y hy

instance instFactRescalingNaturality
    [Fact CovariantJetBlowUpScaling] [Fact LeftRightMulIsDoubleCover] [Fact DeformationOperatorCovariant] [Fact FiberActionProperties] [Fact DeformationOperatorIsCovariantFirstOrder] [Fact ParallelMapProperties]
    [Fact LocalIsometryNaturality] [Fact FieldEquationTransitionCovariance] [Fact ConnectionTransitionCovariance] : Fact RescalingNaturality := ⟨rescalingNaturality⟩

end MonopoleEquations
