import MonopoleEquations.ConnectionsAndCurvature.ConformalChangeAndConstantCurvature
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.GaugeRepresentations.QuaternionCoordinates
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace ConstantCurvatureFrames

theorem toQuaternion_eq_sum (v : RealFourSpace) : toQuaternion v = ∑ m, v m • quaternionBasis m := by
  ext <;> simp [toQuaternion, Fin.sum_univ_four, quaternionBasis]

def toQuaternionCLM : RealFourSpace →L[ℝ] ℍ := ∑ m : Fin 4, (EuclideanSpace.proj m : RealFourSpace →L[ℝ] ℝ).smulRight (quaternionBasis m)

theorem toQuaternionCLM_apply (v : RealFourSpace) : toQuaternionCLM v = toQuaternion v := by
  rw [toQuaternion_eq_sum]; simp [toQuaternionCLM]

def ofQuaternionCLM : ℍ →L[ℝ] RealFourSpace := LinearMap.toContinuousLinearMap
  { toFun := ofQuaternion
    map_add' := fun x y => by ext i; fin_cases i <;> simp [ofQuaternion, quaternionCoords]
    map_smul' := fun c x => by ext i; fin_cases i <;> simp [ofQuaternion, quaternionCoords] }

theorem ofQuaternionCLM_apply (p : ℍ) : ofQuaternionCLM p = ofQuaternion p := rfl

theorem toQuaternion_ofQuaternion (p : ℍ) : toQuaternion (ofQuaternion p) = p := by
  ext <;> simp [toQuaternion, ofQuaternion, quaternionCoords]

theorem ofQuaternion_toQuaternion (y : RealFourSpace) : ofQuaternion (toQuaternion y) = y := by
  ext i; fin_cases i <;> simp [toQuaternion, ofQuaternion, quaternionCoords]

theorem norm_toQuaternion (y : RealFourSpace) : ‖toQuaternion y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), quaternion_norm_sq_eq_coords, EuclideanSpace.real_norm_sq_eq]
  simp [toQuaternion, Fin.sum_univ_four]

theorem toQuaternion_leftRightMulCLM (p q : ℍ) (v : RealFourSpace) : toQuaternion (leftRightMulCLM p q v) = p * toQuaternion v * star q := by
  have hc : ∀ n, p * quaternionBasis n * star q = ∑ m, leftRightMulMatrix p q m n • quaternionBasis m := fun n => eq_sum_quaternionCoords_smul_quaternionBasis _
  rw [toQuaternion_eq_sum, toQuaternion_eq_sum, Finset.mul_sum, Finset.sum_mul]
  simp_rw [mul_smul_comm, smul_mul_assoc, hc, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [leftRightMulCLM, piLpCLM_apply, piLpProj_apply, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_comm]

theorem contDiff_toQuaternion : ContDiff ℝ ∞ toQuaternion := by
  have : toQuaternion = fun v => toQuaternionCLM v := funext fun v => (toQuaternionCLM_apply v).symm
  rw [this]; exact toQuaternionCLM.contDiff

theorem contDiff_ofQuaternion : ContDiff ℝ ∞ ofQuaternion := ofQuaternionCLM.contDiff

theorem toQuaternion_identification_spec : (∀ p, toQuaternion (ofQuaternion p) = p) ∧ (∀ y, ofQuaternion (toQuaternion y) = y) ∧ (∀ y, ‖toQuaternion y‖ = ‖y‖) ∧
    (∀ p q y, toQuaternion (leftRightMulCLM p q y) = p * toQuaternion y * star q) ∧ ContDiff ℝ ∞ toQuaternion ∧ ContDiff ℝ ∞ ofQuaternion :=
  ⟨toQuaternion_ofQuaternion, ofQuaternion_toQuaternion, norm_toQuaternion, toQuaternion_leftRightMulCLM, contDiff_toQuaternion, contDiff_ofQuaternion⟩

theorem flat_torsionFreeMetricConnection_eq_zero : Frame.flat.torsionFreeMetricConnection = 0 := by
  funext x i; ext w j
  simp [Frame.torsionFreeMetricConnection]

theorem flat_curvatureTensor_eq_zero (x : RealFourSpace) (i j k l : Fin 4) : Frame.flat.curvatureTensor x i j k l = 0 := by
  simp [Frame.curvatureTensor, curvature, flat_torsionFreeMetricConnection_eq_zero, Frame.directionalDeriv]

theorem flat_hasConstSectionalCurvature_zero : Frame.flat.HasConstSectionalCurvature Set.univ 0 := by
  intro x _ i j k l; simp [flat_curvatureTensor_eq_zero]

theorem curvature_eq_of_hasConstSectionalCurvature {e : Frame} {U : Set RealFourSpace} {K : ℝ} (h : e.HasConstSectionalCurvature U K) (x : RealFourSpace) (hx : x ∈ U) :
    e.scalarCurvature x = 12 * K ∧
    (∀ j k, e.contractedCurvature x j k = if j = k then 3 * K else 0) ∧
    (∀ a b, e.curvatureSelfDualBlock x a b = if a = b then -2 * K else 0) ∧
    (∀ a b, e.curvatureAntiSelfDualBlock x a b = if a = b then -2 * K else 0) ∧ ∀ a b, e.curvatureMixedBlock x a b = 0 := by
  have hric : ∀ j k, e.contractedCurvature x j k = if j = k then 3 * K else 0 := by
    intro j k
    simp only [Frame.contractedCurvature, h x hx]
    fin_cases j <;> fin_cases k <;> simp [Fin.sum_univ_four] <;> ring
  refine ⟨?_, hric, ?_, ?_, ?_⟩
  · simp only [Frame.scalarCurvature, hric]; simp [Fin.sum_univ_four]; ring
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [Frame.curvatureSelfDualBlock, selfDualComponents, cotangentTensorEntry, Frame.curvatureAsTensor, h x hx] <;> ring
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [Frame.curvatureAntiSelfDualBlock, antiSelfDualComponents, cotangentTensorEntry, Frame.curvatureAsTensor, h x hx] <;> ring
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [Frame.curvatureMixedBlock, selfDualComponents, antiSelfDualComponents, cotangentTensorEntry, Frame.curvatureAsTensor, h x hx] <;> ring

end ConstantCurvatureFrames
end MonopoleEquations
