import MonopoleEquations.BundlePairOrientation.QuaternionicRealComponents
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace QuaternionicVectorRealSplitting

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section
variable {A W W' : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
@[simp] theorem orthogonalSumProd_fst (f : A →L[ℝ] W) (g : A →L[ℝ] W') (x : A) : (orthogonalSumProd f g x).fst = f x := rfl
@[simp] theorem orthogonalSumProd_snd (f : A →L[ℝ] W) (g : A →L[ℝ] W') (x : A) : (orthogonalSumProd f g x).snd = g x := rfl
theorem selfDualTensorMap_apply (q : ℍ) (κ : W →L[ℝ] W') (w : SelfDualTensor W) (a : Fin 3) :
    selfDualTensorMap q κ w a = ∑ b, conjImMatrix q a b • κ (w b) := by
  simp [selfDualTensorMap]
theorem cotangentTensorMap_apply (O : RealFourSpace →L[ℝ] RealFourSpace) (κ : W →L[ℝ] W') (w : CotangentTensor W) (i : Fin 4) :
    pullbackTensorMap O κ w i = ∑ j, O (EuclideanSpace.single i 1) j • κ (w j) := by
  simp [pullbackTensorMap]
end

theorem leftRightMulCLM_single (p q : ℍ) (m j : Fin 4) :
    leftRightMulCLM p q (EuclideanSpace.single m 1) j = leftRightMulMatrix p q j m := by
  simp [leftRightMulCLM]

variable (ι) in
def realImagEquiv : QuaternionInnerProductSpace ι ≃L[ℝ] OrthogonalSum (EuclideanSpace ℝ ι) (SelfDualTensor (EuclideanSpace ℝ ι)) :=
  ContinuousLinearEquiv.equivOfInverse (realImagComponents ι) (ofRealImagComponents ι) ofRealImagComponents_realImagComponents realImagComponents_ofRealImagComponents
variable (ι) in
def negStarCotangentEquiv : QuaternionInnerProductSpace ι ≃L[ℝ] CotangentTensor (EuclideanSpace ℝ ι) :=
  ContinuousLinearEquiv.equivOfInverse (negStarComponents ι) (ofNegStarComponents ι) ofNegStarComponents_negStarComponents negStarComponents_ofNegStarComponents
theorem coe_realImagEquiv : (realImagEquiv ι : QuaternionInnerProductSpace ι →L[ℝ] _) = realImagComponents ι := rfl
theorem coe_negStarCotangentEquiv : (negStarCotangentEquiv ι : QuaternionInnerProductSpace ι →L[ℝ] _) = negStarComponents ι := rfl

theorem realImagComponents_comp_of_eq_conj (p : ℍ) (hp : p * star p = 1) (A : QuaternionInnerProductSpace ι →L[ℝ] QuaternionInnerProductSpace ι)
    (N : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hA : ∀ v i, A v i = p * QuaternionInnerProductSpace.realMatrixAction N v i * star p) :
    realImagComponents ι ∘L A = orthogonalSumProd (N ∘L orthogonalSumFst _ _) (selfDualTensorMap p N ∘L orthogonalSumSnd _ _) ∘L realImagComponents ι := by
  ext1 v
  apply orthogonalSum_ext
  · ext i
    simp only [ContinuousLinearMap.comp_apply, orthogonalSumProd_fst, orthogonalSumFst_apply, realImagComponents_fst, hA, re_mul_mul_star_of_mul_star_eq_one _ _ hp, realMatrixAction_apply_re]
    rw [apply_eq_sum_mul_apply_single]
    simp [realImagComponents_fst]
  · ext a i
    simp only [ContinuousLinearMap.comp_apply, orthogonalSumProd_snd, orthogonalSumSnd_apply, realImagComponents_snd, hA, imCoords_mul_mul_star, imCoords_realMatrixAction_apply]
    rw [selfDualTensorMap_apply]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [apply_eq_sum_mul_apply_single N _ i]
    simp [realImagComponents_snd]

theorem negStarComponents_comp_of_eq_mul_mul_star (p q : ℍ) (A : QuaternionInnerProductSpace ι →L[ℝ] QuaternionInnerProductSpace ι)
    (N : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (hA : ∀ v i, A v i = q * QuaternionInnerProductSpace.realMatrixAction N v i * star p) :
    negStarComponents ι ∘L A = pullbackTensorMap (leftRightMulCLM (star p) (star q)) N ∘L negStarComponents ι := by
  ext v m l
  simp only [ContinuousLinearMap.comp_apply, negStarComponents_apply, hA, star_mul, star_star, ← mul_assoc]
  rw [cotangentTensorMap_apply, quaternionCoords_mul_mul_star]
  simp only [quaternionCoords_star_realMatrixAction_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    leftRightMulCLM_single, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [apply_eq_sum_mul_apply_single N _ l]
  simp [negStarComponents_apply, Finset.mul_sum]

theorem negStarComponents_comp_leftMul_star (m : Fin 4) :
    negStarComponents ι ∘L QuaternionInnerProductSpace.leftMul (star (quaternionBasis m)) = codiffSelfDualSymbolAdjoint (EuclideanSpace ℝ ι) m ∘L realImagComponents ι := by
  ext v j l
  simp only [ContinuousLinearMap.comp_apply, negStarComponents_apply, leftMul_apply, star_mul, star_star]
  rw [neg_quaternionCoords_star_mul_quaternionBasis]
  simp [codiffSelfDualSymbolAdjoint]
  split_ifs <;> simp [realImagComponents_fst, realImagComponents_snd]

end QuaternionicVectorRealSplitting
end MonopoleEquations
