import MonopoleEquations.ConnectionsAndCurvature.GeometricHypothesisInstances
import MonopoleEquations.BubblingCompactness.FieldStrengthPullbackNaturality
import MonopoleEquations.RoundFourSphere.ParallelTransportStatements
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations.QuaternionSimilarityPullback
open MonopoleEquations

variable {r s : ℕ}

theorem quaternionCoords_smul (t : ℝ) (z : ℍ) (m : Fin 4) : quaternionCoords (t • z) m = t * quaternionCoords z m := by
  fin_cases m <;> simp [quaternionCoords]

theorem leftRightMulCLM_smul_left (t : ℝ) (p : ℍ) : leftRightMulCLM (t • p) 1 = t • leftRightMulCLM p 1 := by
  ext v m
  simp only [leftRightMulCLM, piLpCLM_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum',
    Finset.sum_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, piLpProj_apply, PiLp.smul_apply,
    smul_eq_mul, leftRightMulMatrix, smul_mul_assoc, quaternionCoords_smul, Finset.mul_sum, mul_assoc]

theorem norm_leftRightMulCLM_one_apply (q : ℍ) (y : RealFourSpace) : ‖leftRightMulCLM q 1 y‖ = ‖q‖ * ‖y‖ := by
  have h := (Fact.out : ConstantCurvatureModels).toQuaternion_ofQuaternion
  rw [← h.2.2.1, h.2.2.2.1, ← h.2.2.1 y, star_one, mul_one, norm_mul]

theorem det_leftRightMulCLM_one {q : ℍ} (hq : q ≠ 0) : (leftRightMulCLM q 1).det = ‖q‖ ^ 4 := by
  have ht0 : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hqq : q = ‖q‖ • (‖q‖⁻¹ • q) := by rw [smul_smul, mul_inv_cancel₀ ht0, one_smul]
  have hn : ‖‖q‖⁻¹ • q‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ht0]
  have h1 : (leftRightMulCLM (‖q‖⁻¹ • q) 1).det = 1 :=
    (((Fact.out : LeftRightMulIsDoubleCover).2.2.1 _ 1 hn norm_one).2.1)
  rw [hqq, leftRightMulCLM_smul_left, ← hqq]
  show LinearMap.det ((‖q‖ • leftRightMulCLM (‖q‖⁻¹ • q) 1 : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) = _
  rw [ContinuousLinearMap.coe_smul, LinearMap.det_smul, finrank_euclideanSpace_fin]
  have h1' : LinearMap.det ((leftRightMulCLM (‖q‖⁻¹ • q) 1 : RealFourSpace →L[ℝ] RealFourSpace) : RealFourSpace →ₗ[ℝ] RealFourSpace) = 1 := h1
  rw [h1', mul_one]

theorem contract_cotangentTensorMap_id (u : RealFourSpace) (O : RealFourSpace →L[ℝ] RealFourSpace) {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (a : CotangentTensor W) :
    contract u (pullbackTensorMap O (ContinuousLinearMap.id ℝ W) a) = contract (O u) a := by
  unfold contract
  have hu : O u = ∑ m, u m • O (EuclideanSpace.single m 1) := by
    conv_lhs => rw [show u = ∑ m, u m • EuclideanSpace.single m (1:ℝ) by
      ext j; simp [Pi.single_apply]]
    simp [map_sum, map_smul]
  rw [hu]
  simp only [cotangentTensorMap_apply, ContinuousLinearMap.id_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Finset.sum_smul, smul_smul]

theorem cotangentTensorMap_smul_left {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (t : ℝ) (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') :
    pullbackTensorMap (t • O) κ = t • pullbackTensorMap O κ := by
  ext w i
  simp [cotangentTensorMap_apply, Finset.smul_sum, smul_smul]

theorem cotangentTensorMap_smul_right {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (t : ℝ) (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') :
    pullbackTensorMap O (t • κ) = t • pullbackTensorMap O κ := by
  ext w i
  simp [cotangentTensorMap_apply, Finset.smul_sum, smul_smul, mul_comm]

theorem conjImMatrix_smul (t : ℝ) (p : ℍ) (a b : Fin 3) : conjImMatrix (t • p) a b = t ^ 2 * conjImMatrix p a b := by
  simp only [conjImMatrix, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul]
  fin_cases a <;> simp [imCoords] <;> ring

theorem selfDualTensorMap_smul {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (t : ℝ) (p : ℍ) (κ : W →L[ℝ] W') (w : SelfDualTensor W) :
    selfDualTensorMap (t • p) κ w = t ^ 2 • selfDualTensorMap p κ w := by
  ext a
  simp [selfDualTensorMap, conjImMatrix_smul, Finset.smul_sum, smul_smul]

theorem selfDualTensorMap_one_id {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (w : SelfDualTensor W) :
    selfDualTensorMap 1 (ContinuousLinearMap.id ℝ W) w = w := by
  ext a
  fin_cases a <;> simp [selfDualTensorMap, conjImMatrix, imCoords, imaginaryUnits, Fin.sum_univ_three]

theorem selfDualTensorMap_zero {W W' : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W'] [InnerProductSpace ℝ W'] (κ : W →L[ℝ] W') (w : SelfDualTensor W) :
    selfDualTensorMap 0 κ w = 0 := by
  ext a
  fin_cases a <;> simp [selfDualTensorMap, conjImMatrix, imCoords]

theorem selfDualParts_cotangentTensorMap_leftRightMulCLM (q : ℍ) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (hF : ∀ i j, F j i = -F i j) :
    antiSelfDualComponents _ (pullbackTensorMap (leftRightMulCLM q 1) (pullbackTensorMap (leftRightMulCLM q 1) (ContinuousLinearMap.id ℝ _)) F) =
      ‖q‖ ^ 2 • antiSelfDualComponents _ F ∧
    selfDualComponents _ (pullbackTensorMap (leftRightMulCLM q 1) (pullbackTensorMap (leftRightMulCLM q 1) (ContinuousLinearMap.id ℝ _)) F) =
      selfDualTensorMap (star q) 1 (selfDualComponents _ F) := by
  have FA : TwoFormDecomposition := Fact.out
  by_cases hq : q = 0
  · subst hq
    have h0 : leftRightMulCLM (0:ℍ) 1 = 0 := by simpa using leftRightMulCLM_smul_left 0 1
    have ht : ∀ (κ : CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s)), pullbackTensorMap (0 : RealFourSpace →L[ℝ] RealFourSpace) κ = 0 := by
      intro κ; simpa using cotangentTensorMap_smul_left 0 (0 : RealFourSpace →L[ℝ] RealFourSpace) κ
    rw [h0, ht]
    simp [selfDualTensorMap_zero]
  · obtain ⟨qh, hqq, hn⟩ : ∃ qh : ℍ, q = ‖q‖ • qh ∧ ‖star qh‖ = 1 := by
      have ht0 : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
      refine ⟨‖q‖⁻¹ • q, by rw [smul_smul, mul_inv_cancel₀ ht0, one_smul], ?_⟩
      rw [norm_star, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ ht0]
    have hO : leftRightMulCLM q 1 = ‖q‖ • leftRightMulCLM (star (star qh)) (star 1) := by
      rw [star_star, star_one, ← leftRightMulCLM_smul_left, ← hqq]
    obtain ⟨hsplit, -, -⟩ := FA.eq_selfDual_add_antiSelfDual_of_skew F hF
    have hA := FA.cotangentTensorMap_inclusion_eq (p := star qh) (q := 1) (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) hn norm_one
    have hG : pullbackTensorMap (leftRightMulCLM q 1) (pullbackTensorMap (leftRightMulCLM q 1) (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s))) F =
        (‖q‖ ^ 2) • (selfDualToTwoTensor _ (selfDualTensorMap (star qh) (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) (selfDualComponents _ F)) +
          antiSelfDualInclusion _ (selfDualTensorMap 1 (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) (antiSelfDualComponents _ F))) := by
      rw [hO]
      simp only [cotangentTensorMap_smul_left, cotangentTensorMap_smul_right, ContinuousLinearMap.smul_apply, smul_smul, pow_two]
      rw [← (hA _).1, ← (hA _).2, ← map_add, ← hsplit]
    obtain ⟨i1, i2, i3, i4, -⟩ := FA.parts_of_inclusions (selfDualTensorMap (star qh) (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) (selfDualComponents _ F))
    obtain ⟨j1, j2, j3, j4, -⟩ := FA.parts_of_inclusions (selfDualTensorMap 1 (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) (antiSelfDualComponents _ F))
    rw [hG]
    refine ⟨?_, ?_⟩
    · rw [map_smul, map_add, i4, j2, zero_add, selfDualTensorMap_one_id]
    · rw [map_smul, map_add, i1, j3, add_zero]
      conv_rhs => rw [hqq, Quaternion.star_smul, selfDualTensorMap_smul]
      rfl

end MonopoleEquations.QuaternionSimilarityPullback
