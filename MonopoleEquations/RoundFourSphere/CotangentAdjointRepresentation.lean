import MonopoleEquations.RoundFourSphere.WeightedSectionStatements
import MonopoleEquations.GaugeRepresentations.GaugeAlgebraAdjointAction
open scoped ContDiff Topology RealInnerProductSpace Quaternion
noncomputable section
namespace MonopoleEquations
namespace CotangentAdjointRepresentation
variable {r s : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem sum_inner_quaternionBasis_mul_leftRightMulMatrix (p : ℍ) (m n : Fin 4) : ∑ c, ⟪quaternionBasis c, p⟫ * leftRightMulMatrix 1 (quaternionBasis c) m n = leftRightMulMatrix 1 p m n := by
  fin_cases m <;> fin_cases n <;>
    simp [leftRightMulMatrix, quaternionCoords, quaternionBasis, quaternion_inner_eq_coords, Fin.sum_univ_four, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul]

theorem quaternionRightMulConj_apply (p : ℍ) (a : CotangentTensor W) (m : Fin 4) : quaternionRightMulConj W p a m = ∑ n, leftRightMulMatrix 1 p m n • a n := by
  simp only [quaternionRightMulConj, rightMulConjBasis]
  simp [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [← Finset.sum_smul, sum_inner_quaternionBasis_mul_leftRightMulMatrix]

theorem leftRightMulMatrix_one_star (p : ℍ) (m n : Fin 4) : leftRightMulMatrix 1 (star p) m n = leftRightMulMatrix 1 p n m := by
  have h := leftRightMulMatrix_star 1 p m n
  rwa [star_one] at h

theorem cotangentTensorMap_id_apply {W' : Type} [NormedAddCommGroup W'] [InnerProductSpace ℝ W']
    (κ : W →L[ℝ] W') (a : CotangentTensor W) (m : Fin 4) :
    pullbackTensorMap (ContinuousLinearMap.id ℝ RealFourSpace) κ a m = κ (a m) := by
  simp [pullbackTensorMap]

theorem inner_cotangentTensor (x y : CotangentTensor W) : ⟪x, y⟫ = ∑ m, ⟪x m, y m⟫ := PiLp.inner_apply x y

def idTensorMapLinear : (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) →ₗ[ℝ] (CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s)) where
  toFun := fun κ => pullbackTensorMap (ContinuousLinearMap.id ℝ RealFourSpace) κ
  map_add' := fun κ κ' => ContinuousLinearMap.ext fun a => PiLp.ext fun m => by
    simp only [cotangentTensorMap_id_apply, ContinuousLinearMap.add_apply, PiLp.add_apply]
  map_smul' := fun c κ => ContinuousLinearMap.ext fun a => PiLp.ext fun m => by
    simp only [cotangentTensorMap_id_apply, ContinuousLinearMap.smul_apply, PiLp.smul_apply, RingHom.id_apply]
theorem t2Space_continuousLinearMap {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] : T2Space (F →L[ℝ] F) := inferInstance
local instance instT2SpaceContinuousLinearMapCotangentTensor : T2Space (CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s)) := t2Space_continuousLinearMap
local instance instContinuousSMulContinuousLinearMapCotangentTensor : ContinuousSMul ℝ (CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s)) := IsBoundedSMul.continuousSMul
def idTensorMapContinuousLinear : (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) →L[ℝ] (CotangentTensor (InfinitesimalGaugeAlgebra r s) →L[ℝ] CotangentTensor (InfinitesimalGaugeAlgebra r s)) :=
  LinearMap.toContinuousLinearMap idTensorMapLinear

theorem idTensorMapContinuousLinear_apply (κ : InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (m : Fin 4) :
    idTensorMapContinuousLinear κ a m = κ (a m) := cotangentTensorMap_id_apply κ a m

theorem cotangentAdjointRepresentation_groupAction_eq : (cotangentAdjointRepresentation r s).groupAction = fun g => idTensorMapContinuousLinear (InfinitesimalGaugeAlgebra.adjointAction g) := rfl

theorem cotangentAdjointRepresentation_groupAction_apply (g : GaugeAmbientAlgebra r s) (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (m : Fin 4) : (cotangentAdjointRepresentation r s).groupAction g a m = InfinitesimalGaugeAlgebra.adjointAction g (a m) :=
  cotangentTensorMap_id_apply _ a m

theorem cotangentAdjointRepresentation_quaternionMul_apply (p : ℍ) (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (m : Fin 4) : (cotangentAdjointRepresentation r s).quaternionMul p a m = ∑ n, leftRightMulMatrix 1 p m n • a n :=
  quaternionRightMulConj_apply p a m

theorem cotangentAdjointRepresentation_infinitesimalAction_apply (ξ : InfinitesimalGaugeAlgebra r s) (a : CotangentTensor (InfinitesimalGaugeAlgebra r s)) (m : Fin 4) : (cotangentAdjointRepresentation r s).infinitesimalAction ξ a m = InfinitesimalGaugeAlgebra.bracket ξ (a m) := by
  have hAd : DifferentiableAt ℝ (InfinitesimalGaugeAlgebra.adjointAction : GaugeAmbientAlgebra r s → InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) 1 :=
    (InfinitesimalGaugeAlgebra.contDiff_adjointAction.differentiable (by simp)) 1
  have hfd : HasFDerivAt (cotangentAdjointRepresentation r s).groupAction
      ((idTensorMapContinuousLinear : (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) →L[ℝ] _).comp (fderiv ℝ InfinitesimalGaugeAlgebra.adjointAction (1 : GaugeAmbientAlgebra r s))) 1 := by
    rw [cotangentAdjointRepresentation_groupAction_eq]
    exact (idTensorMapContinuousLinear : (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) →L[ℝ] _).hasFDerivAt.comp (1 : GaugeAmbientAlgebra r s) hAd.hasFDerivAt
  have e : (cotangentAdjointRepresentation r s).infinitesimalAction ξ = fderiv ℝ (cotangentAdjointRepresentation r s).groupAction 1 (InfinitesimalGaugeAlgebra.toGaugeAlgebra ξ) := rfl
  rw [e, hfd.fderiv, ContinuousLinearMap.comp_apply, idTensorMapContinuousLinear_apply]
  have h2 := InfinitesimalGaugeAlgebra.fderiv_adjointAction_toGaugeAlgebra_mul (1 : GaugeAmbientAlgebra r s) ξ
  rw [mul_one, InfinitesimalGaugeAlgebra.adjointAction_one, mul_one] at h2
  rw [h2]

theorem cotangentAdjointRepresentation_isQuaternionicUnitary : (cotangentAdjointRepresentation r s).IsQuaternionicUnitary where
  quaternionMul_one := by
    ext a m
    rw [cotangentAdjointRepresentation_quaternionMul_apply]
    simp [leftRightMulMatrix_one]
  quaternionMul_mul := fun p p' => by
    ext a m
    rw [cotangentAdjointRepresentation_quaternionMul_apply, ContinuousLinearMap.mul_apply, cotangentAdjointRepresentation_quaternionMul_apply]
    simp only [cotangentAdjointRepresentation_quaternionMul_apply]
    have h : ∀ n, leftRightMulMatrix 1 (p * p') m n = ∑ k, leftRightMulMatrix 1 p m k * leftRightMulMatrix 1 p' k n := fun n => by
      have := leftRightMulMatrix_mul 1 p 1 p' m n; rwa [one_mul] at this
    simp only [h, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
  inner_quaternionMul_left := fun p v w => by
    rw [inner_cotangentTensor (W := InfinitesimalGaugeAlgebra r s), inner_cotangentTensor (W := InfinitesimalGaugeAlgebra r s)]
    simp only [cotangentAdjointRepresentation_quaternionMul_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, leftRightMulMatrix_one_star]
    rw [Finset.sum_comm]
  contDiff_groupAction := by
    rw [cotangentAdjointRepresentation_groupAction_eq]
    exact (idTensorMapContinuousLinear : (InfinitesimalGaugeAlgebra r s →L[ℝ] InfinitesimalGaugeAlgebra r s) →L[ℝ] _).contDiff.comp InfinitesimalGaugeAlgebra.contDiff_adjointAction
  groupAction_one := by
    ext a m
    rw [cotangentAdjointRepresentation_groupAction_apply, InfinitesimalGaugeAlgebra.adjointAction_one]; rfl
  groupAction_mul := fun g h => by
    ext a m
    rw [cotangentAdjointRepresentation_groupAction_apply, ContinuousLinearMap.mul_apply, cotangentAdjointRepresentation_groupAction_apply, cotangentAdjointRepresentation_groupAction_apply, InfinitesimalGaugeAlgebra.adjointAction_mul]; rfl
  inner_groupAction_left := fun g v w => by
    rw [inner_cotangentTensor (W := InfinitesimalGaugeAlgebra r s), inner_cotangentTensor (W := InfinitesimalGaugeAlgebra r s)]
    simp only [cotangentAdjointRepresentation_groupAction_apply, InfinitesimalGaugeAlgebra.inner_adjointAction_eq_inner_star]
  groupAction_commute_quaternionMul := fun g p => by
    ext a m
    simp only [ContinuousLinearMap.mul_apply, cotangentAdjointRepresentation_groupAction_apply, cotangentAdjointRepresentation_quaternionMul_apply, map_sum, map_smul]

end CotangentAdjointRepresentation
end MonopoleEquations
