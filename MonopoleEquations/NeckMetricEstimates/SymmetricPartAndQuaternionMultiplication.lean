import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
import MonopoleEquations.NeckMetricEstimates.UniformBoundsInverseSqrt
import MonopoleEquations.ConnectionsAndCurvature.SmoothInverseSquareRoot
import MonopoleEquations.NeckMetricEstimates.PositiveSqrtUniqueness
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace PositiveOperatorInverseSqrt

def adjointCLM : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) :=
  AddMonoidHom.toRealLinearMap
    { toFun := fun S => ContinuousLinearMap.adjoint S
      map_zero' := by simp
      map_add' := fun S S' => by simp }
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := RealFourSpace) (F := RealFourSpace)).continuous

theorem adjointCLM_apply (S : RealFourSpace →L[ℝ] RealFourSpace) : adjointCLM S = ContinuousLinearMap.adjoint S := rfl

def symmetricPartCLM : (RealFourSpace →L[ℝ] RealFourSpace) →L[ℝ] (RealFourSpace →L[ℝ] RealFourSpace) := (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ + adjointCLM)

theorem symmetricPartCLM_apply (S : RealFourSpace →L[ℝ] RealFourSpace) (v : RealFourSpace) :
    symmetricPartCLM S v = (1 / 2 : ℝ) • (S v + ContinuousLinearMap.adjoint S v) := rfl

theorem symmetricPartCLM_mem_posDefOperators {S : RealFourSpace →L[ℝ] RealFourSpace} (hS : S ∈ positiveDefiniteOperators) : symmetricPartCLM S ∈ posDefOperators := by
  refine ⟨fun v w => ?_, fun v hv => ?_⟩
  · simp only [symmetricPartCLM_apply, real_inner_smul_left, real_inner_smul_right, inner_add_left,
      inner_add_right, ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    ring
  · simp only [symmetricPartCLM_apply, real_inner_smul_left, inner_add_left,
      ContinuousLinearMap.adjoint_inner_left]
    have h1 := hS v hv
    have h2 : ⟪v, S v⟫ = ⟪S v, v⟫ := real_inner_comm _ _
    linarith

theorem symmetricPartCLM_eq_self {S : RealFourSpace →L[ℝ] RealFourSpace} (hS : S ∈ posDefOperators) : symmetricPartCLM S = S := by
  have h : S = ContinuousLinearMap.adjoint S := (ContinuousLinearMap.eq_adjoint_iff S S).2 hS.1
  ext1 v
  rw [symmetricPartCLM_apply, ← h, ← two_smul ℝ (S v), smul_smul]
  norm_num

def diagonalCLM (e : Fin 4 → ℝ) : RealFourSpace →L[ℝ] RealFourSpace := LinearMap.toContinuousLinearMap
  { toFun := fun v => WithLp.toLp 2 (fun i => e i * v i)
    map_add' := fun v w => by ext i; simp [mul_add]
    map_smul' := fun c v => by ext i; simp; ring }

theorem diagonalCLM_apply (e : Fin 4 → ℝ) (v : RealFourSpace) (i : Fin 4) : diagonalCLM e v i = e i * v i := rfl

theorem diagonalCLM_mem_posDefOperators {e : Fin 4 → ℝ} (he : ∀ i, 0 < e i) : diagonalCLM e ∈ posDefOperators := by
  refine ⟨fun v w => ?_, fun v hv => ?_⟩
  · simp only [PiLp.inner_apply, diagonalCLM_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]; ring
  · simp only [PiLp.inner_apply, diagonalCLM_apply, RCLike.inner_apply, conj_trivial]
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hc; simp only [not_exists, not_not] at hc; exact hv (by ext i; simp [hc i])
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · have := he j; nlinarith [sq_nonneg (v j)]
    · have := he i; have : 0 < v i * v i := mul_self_pos.2 hi; nlinarith

def leftMulQuaternionICLM : RealFourSpace →L[ℝ] RealFourSpace := leftRightMulCLM (imaginaryUnits 0) 1

theorem leftMulQuaternionICLM_apply (v : RealFourSpace) : leftMulQuaternionICLM v = complexStructure v := rfl

theorem inner_leftMulQuaternionICLM [Fact OrthogonalComplexStructureFacts] (x y : RealFourSpace) : ⟪leftMulQuaternionICLM x, leftMulQuaternionICLM y⟫ = ⟪x, y⟫ := by
  let L : RealFourSpace →ₗᵢ[ℝ] RealFourSpace := { toLinearMap := (leftMulQuaternionICLM : RealFourSpace →ₗ[ℝ] RealFourSpace), norm_map' := fun v => (Fact.out : OrthogonalComplexStructureFacts).norm_complexStructure v }
  exact L.inner_map_map x y

theorem leftMulQuaternionICLM_leftMulQuaternionICLM_apply [Fact OrthogonalComplexStructureFacts] (v : RealFourSpace) : leftMulQuaternionICLM (leftMulQuaternionICLM v) = -v := (Fact.out : OrthogonalComplexStructureFacts).complexStructure_complexStructure v

theorem inner_leftMulQuaternionICLM_left [Fact OrthogonalComplexStructureFacts] (x y : RealFourSpace) : ⟪leftMulQuaternionICLM x, y⟫ = -⟪x, leftMulQuaternionICLM y⟫ := by
  rw [← inner_leftMulQuaternionICLM (leftMulQuaternionICLM x) y, leftMulQuaternionICLM_leftMulQuaternionICLM_apply, inner_neg_left]

theorem leftMulQuaternionICLM_ne_zero [Fact OrthogonalComplexStructureFacts] {v : RealFourSpace} (hv : v ≠ 0) : leftMulQuaternionICLM v ≠ 0 := by
  intro h; apply hv; rw [← norm_eq_zero, ← (Fact.out : OrthogonalComplexStructureFacts).norm_complexStructure v, ← leftMulQuaternionICLM_apply, h, norm_zero]

end PositiveOperatorInverseSqrt
end MonopoleEquations
