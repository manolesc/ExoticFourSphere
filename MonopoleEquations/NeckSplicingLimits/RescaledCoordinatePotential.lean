import MonopoleEquations.NeckSplicingLimits.RescaledFrameTransition
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open Set
noncomputable section
namespace MonopoleEquations
namespace ScaledFrameOperators
variable {r s : ℕ}

section
variable {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W']
  [InnerProductSpace ℝ W']

theorem cotangentTensorMap_apply_eq_sum_single (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (w : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap O κ w i = ∑ j, O (EuclideanSpace.single i 1) j • κ (w j) := by
  simp [pullbackTensorMap, piLpCLM_apply]

theorem cotangentTensorMap_smul_left (c : ℝ) (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (w : CotangentTensor W) :
    pullbackTensorMap (c • O) κ w = c • pullbackTensorMap O κ w := by
  refine PiLp.ext fun i => ?_
  simp only [cotangentTensorMap_apply_eq_sum_single, PiLp.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    Finset.smul_sum, smul_smul]
end

theorem eq_sum_smul_single (v : RealFourSpace) : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v]
  simp [EuclideanSpace.basisFun_apply]

theorem coordinatePotential_gaugeTransform_eq_flat (f : Frame) (y : RealFourSpace) (hf : (f y).IsInvertible) (g : RealFourSpace → GaugeAmbientAlgebra r s) (B X : GaugePotential r s)
    (hX : X y = pullbackTensorMap (f y).inverse (ContinuousLinearMap.id ℝ _) (B y)) :
    coordinatePotential f (gaugeTransform f g B) y = gaugeTransform Frame.flat g X y := by
  have hd : ∀ i, ∑ j, (f y).inverse (EuclideanSpace.single i 1) j • f.directionalDeriv j g y =
      Frame.flat.directionalDeriv i g y := by
    intro i
    have h1 : ∑ j, (f y).inverse (EuclideanSpace.single i 1) j • f y (EuclideanSpace.single j 1) =
        EuclideanSpace.single i 1 := by
      simp only [← map_smul, ← map_sum]
      rw [← eq_sum_smul_single, hf.self_apply_inverse]
    simp only [Frame.directionalDeriv, Frame.basisVector]
    show _ = fderiv ℝ g y (EuclideanSpace.single i 1)
    conv_rhs => rw [← h1]
    rw [map_sum]; simp only [map_smul]
  refine PiLp.ext fun i => ?_
  show pullbackTensorMap (f y).inverse (ContinuousLinearMap.id ℝ _) (gaugeTransform f g B y) i = gaugeTransform Frame.flat g X y i
  rw [cotangentTensorMap_apply_eq_sum_single]
  simp only [gaugeTransform, PiLp.toLp_apply, ContinuousLinearMap.id_apply, hX, cotangentTensorMap_apply_eq_sum_single, smul_sub,
    Finset.sum_sub_distrib, map_sum, map_smul]
  congr 1
  rw [← hd i, Finset.sum_mul, map_sum]
  simp only [smul_mul_assoc, map_smul]

theorem constantFrameChange_comp_rescaledFrame_inverse [Fact LeftRightMulIsDoubleCover] {e : Frame} {z : RealFourSpace} {lam : ℝ} {pq : ℍ × ℍ} {y : RealFourSpace}
    (hez : (e z).IsInvertible) (hp : ‖pq.1‖ = 1) (hq : ‖pq.2‖ = 1)
    (hy : (e (rescalingMap e z lam pq y)).IsInvertible) :
    constantFrameChange pq ∘L (rescaledFrame e z lam pq y).inverse = (e (rescalingMap e z lam pq y)).inverse ∘L frameLeftRightMulConj e z pq := by
  have hL := frameLeftRightMulConj_isInvertible hez hp hq
  have hO := constantFrameChange_isInvertible hp hq
  have h : (rescaledFrame e z lam pq y).inverse =
      (constantFrameChange pq).inverse ∘L (e (rescalingMap e z lam pq y)).inverse ∘L frameLeftRightMulConj e z pq := by
    apply ContinuousLinearMap.inverse_eq
    · ext1 v
      show (frameLeftRightMulConj e z pq).inverse (e (rescalingMap e z lam pq y) (constantFrameChange pq ((constantFrameChange pq).inverse
        ((e (rescalingMap e z lam pq y)).inverse (frameLeftRightMulConj e z pq v))))) = v
      rw [hO.self_apply_inverse, hy.self_apply_inverse, hL.inverse_apply_self]
    · ext1 v
      show (constantFrameChange pq).inverse ((e (rescalingMap e z lam pq y)).inverse (frameLeftRightMulConj e z pq ((frameLeftRightMulConj e z pq).inverse
        (e (rescalingMap e z lam pq y) (constantFrameChange pq v))))) = v
      rw [hL.self_apply_inverse, hy.inverse_apply_self, hO.inverse_apply_self]
  rw [h]
  ext1 v
  show constantFrameChange pq ((constantFrameChange pq).inverse _) = _
  rw [hO.self_apply_inverse]
  rfl

theorem affinePullback_coordinatePotential_eq_rescaledPotential [Fact LeftRightMulIsDoubleCover] [Fact LocalIsometryNaturality] {e : Frame} (A : GaugePotential r s) {z : RealFourSpace} {lam : ℝ}
    {pq : ℍ × ℍ} {y : RealFourSpace} (hez : (e z).IsInvertible) (hp : ‖pq.1‖ = 1) (hq : ‖pq.2‖ = 1)
    (hy : (e (rescalingMap e z lam pq y)).IsInvertible) :
    affinePullback (coordinatePotential e A) z lam (frameLeftRightMulConj e z pq) y =
      pullbackTensorMap (rescaledFrame e z lam pq y).inverse (ContinuousLinearMap.id ℝ _) (rescaledPotential e A z lam pq y) := by
  have tc := fun O O' => ((Fact.out : LocalIsometryNaturality).cotangentTensorMap_comp (W := InfinitesimalGaugeAlgebra r s) (W' := InfinitesimalGaugeAlgebra r s)
    (W'' := InfinitesimalGaugeAlgebra r s) O O' (ContinuousLinearMap.id ℝ _) (ContinuousLinearMap.id ℝ _)).1
  have hk := constantFrameChange_comp_rescaledFrame_inverse hez hp hq hy
  show pullbackTensorMap (lam • frameLeftRightMulConj e z pq) (ContinuousLinearMap.id ℝ _)
      (pullbackTensorMap (e (rescalingMap e z lam pq y)).inverse (ContinuousLinearMap.id ℝ _) (A (rescalingMap e z lam pq y))) =
    pullbackTensorMap (rescaledFrame e z lam pq y).inverse (ContinuousLinearMap.id ℝ _)
      (lam • pullbackTensorMap (constantFrameChange pq) (ContinuousLinearMap.id ℝ _) (A (rescalingMap e z lam pq y)))
  rw [map_smul]
  have h1 := congrArg (fun T => T (A (rescalingMap e z lam pq y))) (tc (lam • frameLeftRightMulConj e z pq)
    (e (rescalingMap e z lam pq y)).inverse)
  have h2 := congrArg (fun T => T (A (rescalingMap e z lam pq y))) (tc (rescaledFrame e z lam pq y).inverse (constantFrameChange pq))
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  rw [h1, h2, hk, ContinuousLinearMap.comp_smul, cotangentTensorMap_smul_left]

end ScaledFrameOperators
end MonopoleEquations
