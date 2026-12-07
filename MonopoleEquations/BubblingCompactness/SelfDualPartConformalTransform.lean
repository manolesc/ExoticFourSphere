import MonopoleEquations.BubblingCompactness.QuaternionInversionDerivative
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace QuaternionInversion
variable {r s : ℕ}

theorem bracket_swap (ξ η : InfinitesimalGaugeAlgebra r s) : InfinitesimalGaugeAlgebra.bracket η ξ = -InfinitesimalGaugeAlgebra.bracket ξ η := by
  simp [InfinitesimalGaugeAlgebra.bracket]

theorem structureCoeff_swap (e : Frame) (i j k : Fin 4) (x : RealFourSpace) : e.structureCoeff j i k x = -e.structureCoeff i j k x := by
  simp only [Frame.structureCoeff]
  rw [VectorField.lieBracket_swap]
  simp

theorem fieldStrength_swap (e : Frame) (A : GaugePotential r s) (x : RealFourSpace) (i j : Fin 4) :
    fieldStrength e A x j i = -fieldStrength e A x i j := by
  simp only [fieldStrength, PiLp.toLp_apply]
  rw [bracket_swap]
  have hc : ∀ k, e.structureCoeff j i k x = -e.structureCoeff i j k x := fun k => structureCoeff_swap e i j k x
  simp only [hc, neg_smul, Finset.sum_neg_distrib]
  abel

theorem cotangentTensorMap_cotangentTensorMap_id_apply (O : RealFourSpace →L[ℝ] RealFourSpace) (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (i j : Fin 4) :
    pullbackTensorMap O (pullbackTensorMap O (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s))) F i j =
      ∑ m, ∑ n, (matrixEntry O m i * matrixEntry O n j) • F m n := by
  simp [pullbackTensorMap, matrixEntry, Finset.smul_sum, mul_smul]

theorem sum_sq_conjImMatrix_mul_eq_of_norm_eq_one (p : ℍ) (hp : ‖p‖ = 1) (x : Fin 3 → ℝ) :
    ∑ a, (∑ b, conjImMatrix p a b * x b) ^ 2 = ∑ a, (x a) ^ 2 := by
  have hn : p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hp, mul_one]
  have key : ∑ a, (∑ b, conjImMatrix p a b * x b) ^ 2 =
      (p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2) ^ 2 * ∑ a, (x a) ^ 2 := by
    simp [Fin.sum_univ_three, conjImMatrix, imCoords, imaginaryUnits]
    ring
  rw [key, hn]; ring

theorem factorNormSq_smul (f : GaugeFactor r s) (c : ℝ) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) :
    factorNormSq f (c • w) = c ^ 2 * factorNormSq f w := by
  simp only [factorNormSq, factorInner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
  split_ifs <;> simp <;> ring

theorem factorNormSq_selfDualTensorMap (f : GaugeFactor r s) (p : ℍ) (hp : ‖p‖ = 1) (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) :
    factorNormSq f (selfDualTensorMap p (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) w) = factorNormSq f w := by
  have hc : ∀ a α, selfDualTensorMap p (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) w a α = ∑ b, conjImMatrix p a b * w b α := by
    intro a α; simp [selfDualTensorMap]
  simp only [factorNormSq, factorInner, hc]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  by_cases h : α.factor = f
  · simp only [h, if_true]
    have := sum_sq_conjImMatrix_mul_eq_of_norm_eq_one p hp (fun b => w b α)
    simpa [sq] using this
  · simp [h]

theorem norm_sq_eq_sum_factorNormSq (w : SelfDualTensor (InfinitesimalGaugeAlgebra r s)) : ‖w‖ ^ 2 = ∑ f, factorNormSq f w := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [factorNormSq, factorInner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp [Finset.sum_ite_eq, sq]

theorem sum_norm_sq_cotangentTensor_apply_eq (F : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) : ∑ i, ∑ j, ‖F i j‖ ^ 2 = ‖F‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.norm_sq_eq_of_L2]

theorem selfDualPart_antiSelfDualPart_conformal_transform [Fact TwoFormDecomposition] (F F' : CotangentTensor (CotangentTensor (InfinitesimalGaugeAlgebra r s))) (c : ℝ) (p q : ℍ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hF : ∀ i j, F j i = -F i j)
    (hrel : ∀ i j, F' i j = ∑ m, ∑ n, (matrixEntry (c • leftRightMulCLM (star p) (star q)) m i *
      matrixEntry (c • leftRightMulCLM (star p) (star q)) n j) • F m n) :
    selfDualComponents _ F' = c ^ 2 • selfDualTensorMap p (ContinuousLinearMap.id ℝ _) (selfDualComponents _ F) ∧
    antiSelfDualComponents _ F' = c ^ 2 • selfDualTensorMap q (ContinuousLinearMap.id ℝ _) (antiSelfDualComponents _ F) := by
  set R := leftRightMulCLM (star p) (star q) with hR
  have hF'eq : F' = c ^ 2 • pullbackTensorMap R (pullbackTensorMap R (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s))) F := by
    refine PiLp.ext fun i => PiLp.ext fun j => ?_
    rw [hrel]
    simp only [PiLp.smul_apply, cotangentTensorMap_cotangentTensorMap_id_apply, Finset.smul_sum, smul_smul]
    apply Finset.sum_congr rfl; intro m _
    apply Finset.sum_congr rfl; intro n _
    congr 1; simp [matrixEntry]; ring
  have hsplit := ((Fact.out : TwoFormDecomposition).eq_selfDual_add_antiSelfDual_of_skew F hF).1
  have hact := (Fact.out : TwoFormDecomposition).cotangentTensorMap_inclusion_eq (ContinuousLinearMap.id ℝ (InfinitesimalGaugeAlgebra r s)) hp hq
  have hinn := (Fact.out : TwoFormDecomposition).parts_of_inclusions (W := InfinitesimalGaugeAlgebra r s)
  set P := selfDualComponents _ F
  set Mm := antiSelfDualComponents _ F
  rw [hF'eq, hsplit, map_add, (hact _).1, (hact _).2]
  simp [map_smul, map_add, (hinn _).1, (hinn _).2.1, (hinn _).2.2.1, (hinn _).2.2.2.1]

end QuaternionInversion
end MonopoleEquations
