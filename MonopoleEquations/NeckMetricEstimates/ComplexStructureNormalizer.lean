import MonopoleEquations.NeckMetricEstimates.ChartAndCurvatureHypotheses
import MonopoleEquations.ConnectionsAndCurvature.LeftRightMulDoubleCover
import MonopoleEquations.GaugeRepresentations.ActionKernelUpToSign
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace ComplexStructureNormalizer
open LeftRightQuaternionMul QuaternionStarNorm

theorem complexStructure_apply (v : RealFourSpace) : complexStructure v = WithLp.toLp 2 ![-v 1, v 0, -v 3, v 2] := by
  ext m
  fin_cases m <;> simp [complexStructure, leftRightMulCLM, leftRightMulMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem complexStructure_complexPairToRealFourSpace (z : ℂ × ℂ) : complexStructure (complexPairToRealFourSpace z) = complexPairToRealFourSpace (Complex.I • z) := by
  ext m; fin_cases m <;> simp [complexStructure_apply, complexPairToRealFourSpace]

theorem complexStructure_complexStructure (v : RealFourSpace) : complexStructure (complexStructure v) = -v := by
  ext m; fin_cases m <;> simp [complexStructure_apply]

theorem norm_complexStructure (v : RealFourSpace) : ‖complexStructure v‖ = ‖v‖ := by
  rw [complexStructure]; exact norm_leftRightMulCLM_apply (norm_imaginaryUnits 0) norm_one v

def CommutesWithComplexStructureUpTo (O : RealFourSpace →L[ℝ] RealFourSpace) (c : ℝ) : Prop := ∀ v, O (complexStructure v) = c • complexStructure (O v)

theorem normalizesComplexStructure_iff (O : RealFourSpace →L[ℝ] RealFourSpace) : NormalizesComplexStructure O ↔ ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ CommutesWithComplexStructureUpTo O c := by
  constructor
  · rintro (h | h)
    · exact ⟨1, Or.inl rfl, fun v => by rw [h, one_smul]⟩
    · exact ⟨-1, Or.inr rfl, fun v => by rw [h, neg_one_smul]⟩
  · rintro ⟨c, rfl | rfl, h⟩
    · exact Or.inl fun v => by rw [h, one_smul]
    · exact Or.inr fun v => by rw [h, neg_one_smul]

theorem commutesWithComplexStructureUpTo_comp {O O' : RealFourSpace →L[ℝ] RealFourSpace} {c c' : ℝ} (h : CommutesWithComplexStructureUpTo O c) (h' : CommutesWithComplexStructureUpTo O' c') :
    CommutesWithComplexStructureUpTo (O ∘L O') (c * c') := by
  intro v
  simp only [ContinuousLinearMap.comp_apply]
  rw [h', map_smul, h, smul_smul, mul_comm]

theorem complexStructureSign_eq_of_isometry {O : RealFourSpace →L[ℝ] RealFourSpace} {c : ℝ} (hO : ∀ v, ‖O v‖ = ‖v‖) (h : CommutesWithComplexStructureUpTo O c) : complexStructureSign O = c := by
  unfold complexStructureSign
  rw [h, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_complexStructure, hO, EuclideanSpace.norm_single]
  simp

theorem det_ne_zero_of_isInvertible {O : RealFourSpace →L[ℝ] RealFourSpace} (h : O.IsInvertible) : O.det ≠ 0 := by
  obtain ⟨e, rfl⟩ := h
  exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero

theorem single_one_eq_complexStructure_single_zero : EuclideanSpace.single (1 : Fin 4) (1 : ℝ) = complexStructure (EuclideanSpace.single 0 1) := by
  ext m; fin_cases m <;> simp [complexStructure_apply]

theorem single_three_eq_complexStructure_single_two : EuclideanSpace.single (3 : Fin 4) (1 : ℝ) = complexStructure (EuclideanSpace.single 2 1) := by
  ext m; fin_cases m <;> simp [complexStructure_apply]

theorem exists_det_eq_sq_add_sq {O : RealFourSpace →L[ℝ] RealFourSpace} {c : ℝ} (hc : c = 1 ∨ c = -1) (h : CommutesWithComplexStructureUpTo O c) :
    ∃ X Y : ℝ, O.det = X ^ 2 + Y ^ 2 := by
  have h1 : O (EuclideanSpace.single 1 1) = c • complexStructure (O (EuclideanSpace.single 0 1)) := by
    rw [single_one_eq_complexStructure_single_zero, h]
  have h3 : O (EuclideanSpace.single 3 1) = c • complexStructure (O (EuclideanSpace.single 2 1)) := by
    rw [single_three_eq_complexStructure_single_two, h]
  rw [det_eq_det_matrix_single]
  generalize hu : O (EuclideanSpace.single 0 1) = u at h1
  generalize hw : O (EuclideanSpace.single 2 1) = w at h3
  refine ⟨u 0 * w 2 - u 1 * w 3 - w 0 * u 2 + w 1 * u 3,
    u 0 * w 3 + u 1 * w 2 - w 0 * u 3 - w 1 * u 2, ?_⟩
  have hM : (Matrix.of fun m n : Fin 4 => O (EuclideanSpace.single n 1) m) =
      !![u 0, -c * u 1, w 0, -c * w 1; u 1, c * u 0, w 1, c * w 0;
        u 2, -c * u 3, w 2, -c * w 3; u 3, c * u 2, w 3, c * w 2] := by
    ext m n
    fin_cases m <;> fin_cases n <;> simp [h1, h3, hu, hw, complexStructure_apply]
  rw [hM]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, show (Fin.succAbove (1 : Fin 4) 2) = 3 from rfl,
    show (Fin.succAbove (2 : Fin 4) 2) = 3 from rfl, show (Fin.succAbove (3 : Fin 4) 2) = 2 from rfl]
  rcases hc with rfl | rfl <;> ring

theorem det_pos_of_normalizesComplexStructure {O : RealFourSpace →L[ℝ] RealFourSpace} (hi : O.IsInvertible) (hJ : NormalizesComplexStructure O) : 0 < O.det := by
  obtain ⟨c, hc, h⟩ := (normalizesComplexStructure_iff O).1 hJ
  obtain ⟨X, Y, hXY⟩ := exists_det_eq_sq_add_sq hc h
  have := det_ne_zero_of_isInvertible hi
  rw [hXY] at this ⊢
  exact lt_of_le_of_ne (by positivity) (Ne.symm this)

end ComplexStructureNormalizer
end MonopoleEquations
