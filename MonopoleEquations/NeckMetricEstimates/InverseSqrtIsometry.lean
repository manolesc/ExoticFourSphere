import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
import MonopoleEquations.NeckMetricEstimates.UniformBoundsInverseSqrt
import MonopoleEquations.ConnectionsAndCurvature.SmoothInverseSquareRoot
import MonopoleEquations.NeckMetricEstimates.SymmetricPartAndQuaternionMultiplication
open scoped RealInnerProductSpace ContDiff Topology
open Metric Set Filter
noncomputable section
namespace MonopoleEquations
namespace PositiveOperatorInverseSqrt

open ContinuousLinearMap in
theorem exists_isSmoothInverseSqrt : ∃ f, IsSmoothInverseSqrt f := by
  obtain ⟨f0, hf0, -, hf0'⟩ := (Fact.out : ExistsSmoothInvSqrt)
  refine ⟨f0 ∘ symmetricPartCLM, hf0.comp symmetricPartCLM.contDiff.contDiffOn (fun S hS => symmetricPartCLM_mem_posDefOperators hS), fun S hS => ?_⟩
  simp only [Function.comp_apply, symmetricPartCLM_eq_self hS]
  exact ⟨(hf0' S hS).1, (hf0' S hS).2.1⟩

theorem isSmoothInverseSqrt_inverseSqrt : IsSmoothInverseSqrt inverseSqrt := Classical.epsilon_spec exists_isSmoothInverseSqrt

theorem inverseSqrt_eq_of_mul_mul_eq_one {S : RealFourSpace →L[ℝ] RealFourSpace} (hS : S ∈ posDefOperators) {T : RealFourSpace →L[ℝ] RealFourSpace} (hT : T ∈ posDefOperators)
    (h : T * S * T = 1) : inverseSqrt S = T :=
  eq_of_mul_self_eq_of_mem_posDefOperators (isSmoothInverseSqrt_inverseSqrt.2 S hS).1 hT (mul_self_eq_of_mul_mul_eq_one (isSmoothInverseSqrt_inverseSqrt.2 S hS).2 h)

theorem apply_apply_apply_eq_of_mul_mul_eq_one {S T : RealFourSpace →L[ℝ] RealFourSpace} (h : T * S * T = 1) (y : RealFourSpace) : T (S (T y)) = y := by
  have := congrArg (fun X : RealFourSpace →L[ℝ] RealFourSpace => X y) h
  simpa using this

theorem det_mul (A B : RealFourSpace →L[ℝ] RealFourSpace) : (A * B).det = A.det * B.det := by
  show LinearMap.det ((A : RealFourSpace →ₗ[ℝ] RealFourSpace) * (B : RealFourSpace →ₗ[ℝ] RealFourSpace)) = _
  exact map_mul _ _ _

theorem det_one : (1 : RealFourSpace →L[ℝ] RealFourSpace).det = 1 := by
  show LinearMap.det (1 : RealFourSpace →ₗ[ℝ] RealFourSpace) = 1
  exact map_one _

theorem isInvertible_inverseSqrt_and_det_pos (S : RealFourSpace →L[ℝ] RealFourSpace) (hS : S ∈ posDefOperators) :
    (inverseSqrt S).IsInvertible ∧ 0 < (inverseSqrt S).det ∧ (inverseSqrt S).det ^ 2 * S.det = 1 ∧
      (inverseSqrt S).inverse = inverseSqrt S * S ∧ ∀ v w, ⟪S (inverseSqrt S v), inverseSqrt S w⟫ = ⟪v, w⟫ := by
  have hT := isSmoothInverseSqrt_inverseSqrt.2 S hS
  have hc := mul_comm_of_mul_mul_eq_one hT.2
  have h1 : inverseSqrt S * (inverseSqrt S * S) = 1 := by rw [hc, ← mul_assoc, hT.2]
  have h1' : (inverseSqrt S).comp (inverseSqrt S * S) = ContinuousLinearMap.id ℝ RealFourSpace := h1
  have h2' : (inverseSqrt S * S).comp (inverseSqrt S) = ContinuousLinearMap.id ℝ RealFourSpace := hT.2
  refine ⟨ContinuousLinearMap.IsInvertible.of_inverse h1' h2', ?_, ?_,
    ContinuousLinearMap.inverse_eq h1' h2', fun v w => ?_⟩
  · obtain ⟨f0, -, -, hf0'⟩ := (Fact.out : ExistsSmoothInvSqrt)
    have e := inverseSqrt_eq_of_mul_mul_eq_one hS (hf0' S hS).1 (hf0' S hS).2.1
    rw [e]; exact (hf0' S hS).2.2.2.1
  · have := congrArg ContinuousLinearMap.det hT.2
    rw [det_mul, det_mul, det_one] at this
    rw [← this]; ring
  · rw [← hT.1.1, apply_apply_apply_eq_of_mul_mul_eq_one hT.2]

theorem inverseSqrt_complexStructure_comm [Fact OrthogonalComplexStructureFacts] (S : RealFourSpace →L[ℝ] RealFourSpace) (hS : S ∈ posDefOperators) (hJ : ∀ v, S (complexStructure v) = complexStructure (S v))
    (v : RealFourSpace) : inverseSqrt S (complexStructure v) = complexStructure (inverseSqrt S v) := by
  have hT := isSmoothInverseSqrt_inverseSqrt.2 S hS
  have hJ' : ∀ v, S (leftMulQuaternionICLM v) = leftMulQuaternionICLM (S v) := hJ
  set T := inverseSqrt S with hTdef
  set T' : RealFourSpace →L[ℝ] RealFourSpace := -(leftMulQuaternionICLM * T * leftMulQuaternionICLM) with hT'def
  have hT'a : ∀ x, T' x = -leftMulQuaternionICLM (T (leftMulQuaternionICLM x)) := fun x => rfl
  have hmem : T' ∈ posDefOperators := by
    refine ⟨fun x y => ?_, fun x hx => ?_⟩
    · have e1 := inner_leftMulQuaternionICLM_left (T (leftMulQuaternionICLM x)) y
      have e2 := inner_leftMulQuaternionICLM_left x (T (leftMulQuaternionICLM y))
      have e3 := hT.1.1 (leftMulQuaternionICLM x) (leftMulQuaternionICLM y)
      rw [hT'a, hT'a, inner_neg_left, inner_neg_right]; linarith
    · have e1 := inner_leftMulQuaternionICLM_left (T (leftMulQuaternionICLM x)) x
      have := hT.1.2 (leftMulQuaternionICLM x) (leftMulQuaternionICLM_ne_zero hx)
      rw [hT'a, inner_neg_left]; linarith
  have htst : T' * S * T' = 1 := by
    ext1 x
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply, hT'a]
    simp only [map_neg, neg_neg, hJ', leftMulQuaternionICLM_leftMulQuaternionICLM_apply, apply_apply_apply_eq_of_mul_mul_eq_one hT.2]
  have hEq : T = T' := inverseSqrt_eq_of_mul_mul_eq_one hS hmem htst
  have := congrArg (fun X : RealFourSpace →L[ℝ] RealFourSpace => X (leftMulQuaternionICLM v)) hEq
  simp only [hT'a, leftMulQuaternionICLM_leftMulQuaternionICLM_apply, map_neg, neg_neg] at this
  exact this

theorem inverseSqrt_smul (S : RealFourSpace →L[ℝ] RealFourSpace) (hS : S ∈ posDefOperators) (c : ℝ) (hc : 0 < c) :
    c • S ∈ posDefOperators ∧ inverseSqrt (c • S) = (√c)⁻¹ • inverseSqrt S := by
  have hT := isSmoothInverseSqrt_inverseSqrt.2 S hS
  have hcS : c • S ∈ posDefOperators := ⟨fun v w => by
      simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, hS.1 v w],
    fun v hv => by
      simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left]; exact mul_pos hc (hS.2 v hv)⟩
  have hs : 0 < (√c)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hc)
  refine ⟨hcS, inverseSqrt_eq_of_mul_mul_eq_one hcS ⟨fun v w => by
      simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, hT.1.1 v w],
    fun v hv => by
      simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left]; exact mul_pos hs (hT.1.2 v hv)⟩ ?_⟩
  have hsq : √c * √c = c := Real.mul_self_sqrt hc.le
  have hne : √c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  ext1 v
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, map_smul, smul_smul,
    apply_apply_apply_eq_of_mul_mul_eq_one hT.2, ContinuousLinearMap.one_apply]
  convert one_smul ℝ v using 2
  field_simp
  linarith

theorem inverseSqrt_diagonal_apply (d : Fin 4 → ℝ) (hd : ∀ i, 0 < d i) (S : RealFourSpace →L[ℝ] RealFourSpace) (hSd : ∀ v i, S v i = d i * v i) :
    S ∈ posDefOperators ∧ ∀ v i, inverseSqrt S v i = (√(d i))⁻¹ * v i := by
  have hS : S = diagonalCLM d := by ext1 v; ext i; rw [hSd, diagonalCLM_apply]
  subst hS
  have he : ∀ i, 0 < (√(d i))⁻¹ := fun i => inv_pos.2 (Real.sqrt_pos.2 (hd i))
  refine ⟨diagonalCLM_mem_posDefOperators hd, fun v i => ?_⟩
  have h := inverseSqrt_eq_of_mul_mul_eq_one (diagonalCLM_mem_posDefOperators hd) (diagonalCLM_mem_posDefOperators he) (by
    ext1 w; ext j
    simp only [ContinuousLinearMap.mul_apply, diagonalCLM_apply, ContinuousLinearMap.one_apply]
    have h1 : √(d j) * √(d j) = d j := Real.mul_self_sqrt (hd j).le
    have h2 : √(d j) ≠ 0 := (Real.sqrt_pos.2 (hd j)).ne'
    field_simp
    rw [Real.sq_sqrt (hd j).le])
  rw [h, diagonalCLM_apply]

end PositiveOperatorInverseSqrt

open PositiveOperatorInverseSqrt in
theorem inverseSqrtProperties_of_orthogonalComplexStructureFacts [Fact OrthogonalComplexStructureFacts] : InverseSqrtProperties where
  isOpen_posSymmPart := isOpen_positiveDefiniteOperators
  invSqrt_spec := isSmoothInverseSqrt_inverseSqrt
  inverseSqrt_eq_of_mul_mul_eq_one := fun _ hS _ hT h => inverseSqrt_eq_of_mul_mul_eq_one hS hT h
  isInvertible_invSqrt_of_mem := isInvertible_inverseSqrt_and_det_pos
  invSqrt_comm_of_comm := inverseSqrt_complexStructure_comm
  inverseSqrt_smul := inverseSqrt_smul
  invSqrt_diagonal := inverseSqrt_diagonal_apply

instance instFactIsometryProperties [Fact OrthogonalComplexStructureFacts] : Fact InverseSqrtProperties := ⟨inverseSqrtProperties_of_orthogonalComplexStructureFacts⟩

end MonopoleEquations
