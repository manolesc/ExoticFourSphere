import MonopoleEquations.NeckSplicingLimits.CoordinatePotentialBounds
open scoped ContDiff Topology Quaternion
open Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace BlowUpFlatLimit
variable {r s : ℕ}

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem cotangentTensorMap_id (w : CotangentTensor W) :
    pullbackTensorMap (ContinuousLinearMap.id ℝ RealFourSpace) (ContinuousLinearMap.id ℝ W) w = w := by
  refine PiLp.ext fun i => ?_
  simp [pullbackTensorMap, EuclideanSpace.single_apply, ite_smul]

theorem cotangentTensorMap_comp (O₁ O₂ : RealFourSpace →L[ℝ] RealFourSpace) (w : CotangentTensor W) :
    pullbackTensorMap O₁ (ContinuousLinearMap.id ℝ W) (pullbackTensorMap O₂ (ContinuousLinearMap.id ℝ W) w) =
      pullbackTensorMap (O₂ ∘L O₁) (ContinuousLinearMap.id ℝ W) w := by
  refine PiLp.ext fun i => ?_
  have h : O₂ (O₁ (EuclideanSpace.single i 1)) =
      ∑ j, O₁ (EuclideanSpace.single i 1) j • O₂ (EuclideanSpace.single j 1) := by
    conv_lhs => rw [← sum_smul_single_eq (O₁ (EuclideanSpace.single i 1))]
    simp [map_sum, map_smul]
  simp only [pullbackTensorMap, piLpCLM_apply, ContinuousLinearMap.comp_apply, h]
  simp [Finset.sum_smul, Finset.smul_sum, smul_smul]
  exact Finset.sum_comm

theorem cotangentTensorMap_cotangentTensorMap_inverse (L : RealFourSpace →L[ℝ] RealFourSpace) (hL : L.IsInvertible) (w : CotangentTensor W) :
    pullbackTensorMap L (ContinuousLinearMap.id ℝ W) (pullbackTensorMap L.inverse (ContinuousLinearMap.id ℝ W) w) = w := by
  rw [cotangentTensorMap_comp, hL.inverse_comp_self, cotangentTensorMap_id]

def cotangentTensorMapLeftCLM (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] :
    (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] (CotangentTensor W →L[ℝ] CotangentTensor W) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun O => pullbackTensorMap O (ContinuousLinearMap.id ℝ W)
      map_add' := fun O₁ O₂ => ContinuousLinearMap.ext fun w => PiLp.ext fun i => by
        simp [pullbackTensorMap, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c O => ContinuousLinearMap.ext fun w => PiLp.ext fun i => by
        simp [pullbackTensorMap, smul_smul, Finset.smul_sum] }

theorem cotangentTensorMapLeftCLM_apply [FiniteDimensional ℝ W] (O : RealFourSpace →L[ℝ] RealFourSpace) (w : CotangentTensor W) :
    cotangentTensorMapLeftCLM W O w = pullbackTensorMap O (ContinuousLinearMap.id ℝ W) w := rfl
end

theorem coordinatePotential_flat (A : GaugePotential r s) (x : RealFourSpace) : coordinatePotential Frame.flat A x = A x := by
  have : Frame.flat.coframe x = ContinuousLinearMap.id ℝ RealFourSpace := by
    simp [Frame.coframe, Frame.flat]
  simp only [coordinatePotential, pullbackPotential, this, id]
  exact cotangentTensorMap_id _

theorem leftRightMulCLM_star_isInvertible_isometry_det (p q : ℍ) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) [Fact LeftRightMulIsDoubleCover] :
    (leftRightMulCLM (star p) (star q)).IsInvertible ∧ (∀ v, ‖leftRightMulCLM (star p) (star q) v‖ = ‖v‖) ∧
      (leftRightMulCLM (star p) (star q)).det = 1 := by
  have hA : LeftRightMulIsDoubleCover := Fact.out
  have h1 := hA.2.2.1 (star p) (star q) (by rw [norm_star, hp]) (by rw [norm_star, hq])
  refine ⟨?_, h1.1, h1.2.1⟩
  have sp : star p * p = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp]; norm_num
  have ps : p * star p = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp]; norm_num
  have sq : star q * q = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq]; norm_num
  have qs : q * star q = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq]; norm_num
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := leftRightMulCLM p q) ?_ ?_
  · have := hA.1 (star p) (star q) p q
    rw [sp, sq, hA.2.1] at this
    exact this.symm
  · have := hA.1 p q (star p) (star q)
    rw [ps, qs, hA.2.1] at this
    exact this.symm

end BlowUpFlatLimit
end MonopoleEquations
