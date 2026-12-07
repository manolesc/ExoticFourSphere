import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
import MonopoleEquations.ConnectionsAndCurvature.ParallelMapProperties
import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryCurvatureNaturality
import MonopoleEquations.ConnectionsAndCurvature.LocalIsometryConnectionNaturality
import MonopoleEquations.ConnectionsAndCurvature.TwoFormDecomposition
import MonopoleEquations.ConnectionsAndCurvature.SpinLiftExistence
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.ConnectionsAndCurvature.LeftRightMulDoubleCover
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCommutator
import MonopoleEquations.ConnectionsAndCurvature.UnitaryCocycleCoboundary
import MonopoleEquations.ConnectionsAndCurvature.LinearODEWellPosedness
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Set Filter
noncomputable section
namespace MonopoleEquations.LocalIsometryInvariance
open MonopoleEquations

def leftMulRep : QuaternionicRepresentation 0 0 ℍ := ⟨ContinuousLinearMap.mul ℝ ℍ, fun _ => 1⟩

theorem leftMulRep_isQuaternionicUnitary : leftMulRep.IsQuaternionicUnitary := by
  refine ⟨?_, ?_, ?_, contDiff_const, rfl, ?_, ?_, ?_⟩
  · ext1 v; exact one_mul v
  · intro a b; ext1 v; exact mul_assoc a b v
  · intro a v w
    simp only [leftMulRep, ContinuousLinearMap.mul_apply']
    simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
    ring
  · intro g h; simp [leftMulRep]
  · intro g v w; simp [leftMulRep]
  · intro g a; simp [leftMulRep]

theorem leftMulRep_infinitesimalAction (ξ : InfinitesimalGaugeAlgebra 0 0) : leftMulRep.infinitesimalAction ξ = 0 := by
  simp [QuaternionicRepresentation.infinitesimalAction, leftMulRep]

theorem leftMulRep_positiveAction (k : SpinGaugeMonoid 0 0) (v : ℍ) : leftMulRep.positiveAction k v = k.1 * v := by
  simp [QuaternionicRepresentation.positiveAction, leftMulRep]

theorem leftMulRep_quaternionMul (a v : ℍ) : leftMulRep.quaternionMul a v = a * v := rfl

theorem antisymmetrize_apply_swap (F : CotangentTensor (CotangentTensor ℝ)) (i j : Fin 4) : antisymmetrize ℝ F j i = -antisymmetrize ℝ F i j := by
  simp [antisymmetrize, cotangentTensorEntry]

theorem norm_sub_unitSelfDualI_sq (a : SelfDualTensor ℝ) : ‖a - unitSelfDualI‖ ^ 2 = ‖a‖ ^ 2 - 2 * a 0 + 1 := by
  have h1 : ⟪a, unitSelfDualI⟫ = a 0 := by
    simp [unitSelfDualI, PiLp.inner_apply, Fin.sum_univ_three]
  have h2 : ‖unitSelfDualI‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [unitSelfDualI, Fin.sum_univ_three]
  rw [norm_sub_sq_real, h1, h2]

theorem re_sq_add_imI_sq_add_imJ_sq_add_imK_sq_eq_one {p : ℍ} (hp : ‖p‖ = 1) : p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 = 1 := by
  rw [← quaternion_norm_sq_eq_coords, hp]; norm_num

theorem conjImMatrix_zero_zero (p : ℍ) : conjImMatrix p 0 0 = p.re ^ 2 + p.imI ^ 2 - p.imJ ^ 2 - p.imK ^ 2 := by
  simp [conjImMatrix, imCoords, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul]; ring

theorem conjImMatrix_zero_zero_eq_one_or_eq_neg_one {p : ℍ} (hN : NormalizesImagI p) (hp : ‖p‖ = 1) :
    (conjImMatrix p 0 0 = 1 ∧ p.imJ = 0 ∧ p.imK = 0) ∨ (conjImMatrix p 0 0 = -1 ∧ p.re = 0 ∧ p.imI = 0) := by
  have h := re_sq_add_imI_sq_add_imJ_sq_add_imK_sq_eq_one hp
  rcases hN with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; refine ⟨?_, h1, h2⟩; rw [conjImMatrix_zero_zero, h1, h2]; rw [h1, h2] at h; linarith
  · right; refine ⟨?_, h1, h2⟩; rw [conjImMatrix_zero_zero, h1, h2]; rw [h1, h2] at h; linarith

theorem imaginaryUnits_zero_mul {p : ℍ} (hN : NormalizesImagI p) (hp : ‖p‖ = 1) : imaginaryUnits 0 * p = conjImMatrix p 0 0 • (p * imaginaryUnits 0) := by
  rcases conjImMatrix_zero_zero_eq_one_or_eq_neg_one hN hp with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rw [h0] <;> ext <;>
    simp [imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, h1, h2]

theorem conjImMatrix_zero_zero_sq {p : ℍ} (hN : NormalizesImagI p) (hp : ‖p‖ = 1) : conjImMatrix p 0 0 ^ 2 = 1 := by
  rcases conjImMatrix_zero_zero_eq_one_or_eq_neg_one hN hp with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0] <;> norm_num

theorem norm_selfDualTensorMap {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (w : SelfDualTensor ℝ) :
    ‖selfDualTensorMap p (1 : ℝ →L[ℝ] ℝ) w‖ = ‖w‖ ∧ ‖selfDualTensorMap q (1 : ℝ →L[ℝ] ℝ) w‖ = ‖w‖ := by
  have FA : TwoFormDecomposition := Fact.out
  have IA : LocalIsometryNaturality := Fact.out
  have AT : LeftRightMulIsDoubleCover := Fact.out
  have hsp : ‖star p‖ = 1 := by rw [norm_star, hp]
  have hsq' : ‖star q‖ = 1 := by rw [norm_star, hq]
  have hO := (AT.2.2.1 (star p) (star q) hsp hsq').1
  have h1 := (IA.norm_cotangentTensorMap (κ := (1 : ℝ →L[ℝ] ℝ)) hO (fun v => by simp)).1
  have h2 := (IA.norm_cotangentTensorMap (κ := pullbackTensorMap (leftRightMulCLM (star p) (star q)) (1 : ℝ →L[ℝ] ℝ)) hO h1).1
  obtain ⟨a1, a2⟩ := FA.cotangentTensorMap_inclusion_eq (W := ℝ) (W' := ℝ) (1 : ℝ →L[ℝ] ℝ) hp hq w
  obtain ⟨-, -, -, -, n1, n2, -, -⟩ := FA.parts_of_inclusions (selfDualTensorMap p (1 : ℝ →L[ℝ] ℝ) w)
  obtain ⟨-, -, -, -, m1, m2, -, -⟩ := FA.parts_of_inclusions (selfDualTensorMap q (1 : ℝ →L[ℝ] ℝ) w)
  obtain ⟨-, -, -, -, k1, k2, -, -⟩ := FA.parts_of_inclusions w
  constructor
  · rw [← n1, ← a1, h2, k1]
  · rw [← m2, ← a2, h2, k2]

theorem selfDualPart_antiSelfDualPart_of_eq_smul_cotangentTensorMap {p q : ℍ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (ε : ℝ) (F F' : CotangentTensor (CotangentTensor ℝ))
    (hF' : ∀ i j, F' j i = -F' i j)
    (hF : F = ε • pullbackTensorMap (leftRightMulCLM (star p) (star q)) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) 1) F') :
    selfDualComponents ℝ F = ε • selfDualTensorMap p 1 (selfDualComponents ℝ F') ∧ antiSelfDualComponents ℝ F = ε • selfDualTensorMap q 1 (antiSelfDualComponents ℝ F') := by
  have FA : TwoFormDecomposition := Fact.out
  obtain ⟨hs, -, -⟩ := FA.eq_selfDual_add_antiSelfDual_of_skew F' hF'
  obtain ⟨a1, a2⟩ := FA.cotangentTensorMap_inclusion_eq (W := ℝ) (W' := ℝ) (1 : ℝ →L[ℝ] ℝ) hp hq (selfDualComponents ℝ F')
  obtain ⟨b1, b2⟩ := FA.cotangentTensorMap_inclusion_eq (W := ℝ) (W' := ℝ) (1 : ℝ →L[ℝ] ℝ) hp hq (antiSelfDualComponents ℝ F')
  have key : pullbackTensorMap (leftRightMulCLM (star p) (star q)) (pullbackTensorMap (leftRightMulCLM (star p) (star q)) 1) F' =
      selfDualToTwoTensor ℝ (selfDualTensorMap p 1 (selfDualComponents ℝ F')) + antiSelfDualInclusion ℝ (selfDualTensorMap q 1 (antiSelfDualComponents ℝ F')) := by
    conv_lhs => rw [hs]
    rw [map_add, a1, b2]
  obtain ⟨x1, -, -, x4, -⟩ := FA.parts_of_inclusions (selfDualTensorMap p (1 : ℝ →L[ℝ] ℝ) (selfDualComponents ℝ F'))
  obtain ⟨-, y2, y3, -, -⟩ := FA.parts_of_inclusions (selfDualTensorMap q (1 : ℝ →L[ℝ] ℝ) (antiSelfDualComponents ℝ F'))
  rw [hF, key]
  constructor
  · rw [map_smul, map_add, x1, y3, add_zero]
  · rw [map_smul, map_add, x4, y2, zero_add]

end MonopoleEquations.LocalIsometryInvariance
