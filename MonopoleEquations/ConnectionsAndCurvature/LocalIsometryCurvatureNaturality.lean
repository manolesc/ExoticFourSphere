import MonopoleEquations.ConnectionsAndCurvature.CurvatureTensorPullback
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace IsometryCovariantPullback

variable {e e' : Frame} {U U' : Set RealFourSpace} {ψ : RealFourSpace → RealFourSpace} {O : RealFourSpace → (RealFourSpace →L[ℝ] RealFourSpace)} {x : RealFourSpace}

theorem curvatureAsTensor_pullback_and_scalarCurvature_eq [Fact LocalIsometryNaturality] [Fact ParallelMapProperties] [Fact CurvatureIdentities] (hI : e.IsLocalIsometry U e' U' ψ O)
    (hx : x ∈ U) :
    e.curvatureAsTensor x = pullbackTensorMap (O x) (pullbackTensorMap (O x) (pullbackTensorMap (O x) (pullbackTensorMap (O x) 1))) (e'.curvatureAsTensor (ψ x)) ∧
      e.scalarCurvature x = e'.scalarCurvature (ψ x) := by
  constructor
  · ext i j k l
    simp only [Frame.curvatureAsTensor, cotangentTensorMap_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      Pi.smul_apply, ContinuousLinearMap.one_apply, smul_eq_mul, Finset.mul_sum]
    rw [curvatureTensor_pullback hI hx]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => ?_
    simp
    ring
  · unfold Frame.scalarCurvature Frame.contractedCurvature
    simp only [curvatureTensor_pullback hI hx]
    conv_lhs => enter [2, j]; rw [sum_comm_past_four]
    rw [sum_comm_past_four]
    have ho := sum_apply_mul_apply_eq_ite_of_isometry_transpose (hI.norm_frameChange_apply x hx)
    have hterm : ∀ a b c d, ∑ j, ∑ i, O x (EuclideanSpace.single i (1 : ℝ)) a *
        O x (EuclideanSpace.single j (1 : ℝ)) b * O x (EuclideanSpace.single j (1 : ℝ)) c *
        O x (EuclideanSpace.single i (1 : ℝ)) d *
        e'.curvatureTensor (ψ x) a b c d =
        (if a = d then 1 else 0) * (if b = c then 1 else 0) * e'.curvatureTensor (ψ x) a b c d := by
      intro a b c d
      rw [← ho a d, ← ho b c]
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [hterm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    exact Finset.sum_comm

end IsometryCovariantPullback

open IsometryCovariantPullback in
theorem naturalUnderLocalIsometry [Fact LocalIsometryNaturality] [Fact ParallelMapProperties] [Fact CurvatureIdentities] : NaturalUnderLocalIsometry where
  isParallel_cotangentTensorMap hI hκ := isParallel_cotangentTensorMap_and_iteratedTensorMap hI hκ
  covariantDeriv_eq_of_isParallel hI hκ hΓ' hu' hu x hx :=
    ⟨covariantDeriv_pullback hI hκ hu' hu hx, fun k => iteratedCovariantDerivTensor_pullback hI hκ hΓ' hu' hu k x hx,
      divergence_pullback hI hκ (contDiffOn_covariantDeriv hI.target_smoothOn hΓ' hu') (fun y hy => covariantDeriv_pullback hI hκ hu' hu hy) hx⟩
  divergence_eq_of_isParallel hI hκ hw' hw x hx := divergence_pullback hI hκ hw' hw hx
  curvature_pullback hI hΓ' x hx i j := curvature_pullback hI hΓ' hx i j
  curvatureAsTensor_eq_and_scalarCurvature_eq hI x hx := curvatureAsTensor_pullback_and_scalarCurvature_eq hI hx

instance instFactNaturalUnderLocalIsometry [Fact LocalIsometryNaturality] [Fact ParallelMapProperties]
    [Fact CurvatureIdentities] : Fact NaturalUnderLocalIsometry := ⟨naturalUnderLocalIsometry⟩

end MonopoleEquations
