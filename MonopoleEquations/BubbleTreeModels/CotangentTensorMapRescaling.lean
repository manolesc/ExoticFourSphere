import MonopoleEquations.BubbleTreeModels.SegmentTransportContinuity
open scoped ContDiff Topology RealInnerProductSpace Quaternion
open MeasureTheory Metric Filter Set
noncomputable section
namespace MonopoleEquations
namespace SegmentTransportContinuity
variable {r s : ℕ}

theorem cotangentTensorMap_comp (O1 O2 : RealFourSpace →L[ℝ] RealFourSpace) (w : CotangentTensor (InfinitesimalGaugeAlgebra r s)) :
    pullbackTensorMap O1 (ContinuousLinearMap.id ℝ _) (pullbackTensorMap O2 (ContinuousLinearMap.id ℝ _) w) =
      pullbackTensorMap (O2 ∘L O1) (ContinuousLinearMap.id ℝ _) w := by
  ext i
  simp only [cotangentTensorMap_apply_eq_sum, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
  conv_rhs => rw [← sum_smul_single_eq (O1 (EuclideanSpace.single i 1))]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, WithLp.ofLp_sum]
  simp [Finset.sum_apply, Finset.sum_mul, mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem cotangentTensorMap_smul (c : ℝ) (O : RealFourSpace →L[ℝ] RealFourSpace) (w : CotangentTensor (InfinitesimalGaugeAlgebra r s)) :
    pullbackTensorMap (c • O) (ContinuousLinearMap.id ℝ _) w = c • pullbackTensorMap O (ContinuousLinearMap.id ℝ _) w := by
  ext i
  simp [cotangentTensorMap_apply_eq_sum, Finset.smul_sum, smul_smul]

theorem comp_inverse_comp_comp_inverse_eq (Oe Ez Ey : RealFourSpace ≃L[ℝ] RealFourSpace) :
    (Oe : RealFourSpace →L[ℝ] RealFourSpace) ∘L (((Ez : RealFourSpace →L[ℝ] RealFourSpace) ∘L (Oe : RealFourSpace →L[ℝ] RealFourSpace)).inverse ∘L
      (Ey : RealFourSpace →L[ℝ] RealFourSpace) ∘L (Oe : RealFourSpace →L[ℝ] RealFourSpace)).inverse =
      (Ey : RealFourSpace →L[ℝ] RealFourSpace).inverse ∘L ((Ez : RealFourSpace →L[ℝ] RealFourSpace) ∘L (Oe : RealFourSpace →L[ℝ] RealFourSpace)) := by
  rw [ContinuousLinearEquiv.comp_coe, ContinuousLinearMap.inverse_equiv,
    ContinuousLinearEquiv.comp_coe, ContinuousLinearEquiv.comp_coe,
    ContinuousLinearMap.inverse_equiv, ContinuousLinearMap.inverse_equiv]
  ext v
  simp

theorem exists_continuousLinearEquiv_eq_leftRightMulCLM [Fact LeftRightMulIsDoubleCover] {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ∃ Oe : RealFourSpace ≃L[ℝ] RealFourSpace, (Oe : RealFourSpace →L[ℝ] RealFourSpace) = leftRightMulCLM (star p) (star q) := by
  obtain ⟨hmul, h1, -⟩ := (Fact.out : LeftRightMulIsDoubleCover)
  have hp1 : star p * p = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp]; simp
  have hp2 : p * star p = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp]; simp
  have hq1 : star q * q = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hq]; simp
  have hq2 : q * star q = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq]; simp
  refine ⟨ContinuousLinearEquiv.equivOfInverse (leftRightMulCLM (star p) (star q)) (leftRightMulCLM p q) (fun v => ?_)
    (fun v => ?_), rfl⟩
  · rw [← ContinuousLinearMap.mul_apply, ← hmul, hp2, hq2, h1]; rfl
  · rw [← ContinuousLinearMap.mul_apply, ← hmul, hp1, hq1, h1]; rfl

theorem coordinatePotential_rescaled_eq_pullbackPotential [Fact LeftRightMulIsDoubleCover] (e : Frame) (A : GaugePotential r s) (z : RealFourSpace) (lam : ℝ) (pq : ℍ × ℍ) (y : RealFourSpace)
    (h1 : ‖pq.1‖ = 1) (h2 : ‖pq.2‖ = 1) (hz : (e z).IsInvertible)
    (hy : (e (rescalingMap e z lam pq y)).IsInvertible) :
    coordinatePotential (rescaledFrame e z lam pq) (rescaledPotential e A z lam pq) y = pullbackPotential (coordinatePotential e A) (rescalingMap e z lam pq)
      (fun _ => lam • (e z ∘L leftRightMulCLM (star pq.1) (star pq.2))) y := by
  obtain ⟨Oe, hOe⟩ := exists_continuousLinearEquiv_eq_leftRightMulCLM h1 h2
  obtain ⟨Ez, hEz⟩ := hz
  obtain ⟨Ey, hEy⟩ := hy
  simp only [coordinatePotential, pullbackPotential, Frame.coframe, rescaledFrame, rescaledPotential, id, map_smul, cotangentTensorMap_comp]
  rw [← hOe, ← hEz, ← hEy, ContinuousLinearMap.comp_smul, cotangentTensorMap_smul, comp_inverse_comp_comp_inverse_eq]

end SegmentTransportContinuity
end MonopoleEquations
