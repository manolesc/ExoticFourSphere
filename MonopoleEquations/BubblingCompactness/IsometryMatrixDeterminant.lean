import MonopoleEquations.BubblingCompactness.BlowUpScalingStatements
open scoped ContDiff Topology RealInnerProductSpace
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace AffineRescalingCovariantDeriv

theorem eq_sum_smul_single (v : RealFourSpace) : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v]
  simp [EuclideanSpace.basisFun_apply]

theorem apply_single_eq_sum_matrixEntry_smul (O : RealFourSpace →L[ℝ] RealFourSpace) (i : Fin 4) :
    O (EuclideanSpace.single i 1) = ∑ j, matrixEntry O j i • EuclideanSpace.single j (1 : ℝ) :=
  eq_sum_smul_single _

theorem inner_map_map_of_norm_map {O : RealFourSpace →L[ℝ] RealFourSpace} (hO : ∀ v, ‖O v‖ = ‖v‖) (v w : RealFourSpace) : ⟪O v, O w⟫ = ⟪v, w⟫ :=
  (⟨O.toLinearMap, hO⟩ : RealFourSpace →ₗᵢ[ℝ] RealFourSpace).inner_map_map v w

def toMatrix (O : RealFourSpace →L[ℝ] RealFourSpace) : Matrix (Fin 4) (Fin 4) ℝ := fun m i => matrixEntry O m i

theorem sum_matrixEntry_mul_col_eq_ite_of_norm_map {O : RealFourSpace →L[ℝ] RealFourSpace} (hO : ∀ v, ‖O v‖ = ‖v‖) (a b : Fin 4) :
    ∑ m, matrixEntry O m a * matrixEntry O m b = if a = b then 1 else 0 := by
  have := inner_map_map_of_norm_map hO (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
  rw [PiLp.inner_apply] at this
  rw [EuclideanSpace.inner_single_left] at this
  simp only [matrixEntry]
  convert this using 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    simp [mul_comm]
  · by_cases h : a = b <;> simp [h]

theorem toMatrix_transpose_mul_self_of_norm_map {O : RealFourSpace →L[ℝ] RealFourSpace} (hO : ∀ v, ‖O v‖ = ‖v‖) : (toMatrix O).transpose * toMatrix O = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, toMatrix, Matrix.one_apply]
  exact sum_matrixEntry_mul_col_eq_ite_of_norm_map hO a b

theorem sum_matrixEntry_mul_row_eq_ite_of_norm_map {O : RealFourSpace →L[ℝ] RealFourSpace} (hO : ∀ v, ‖O v‖ = ‖v‖) (a b : Fin 4) :
    ∑ i, matrixEntry O a i * matrixEntry O b i = if a = b then 1 else 0 := by
  have h := mul_eq_one_comm.1 (toMatrix_transpose_mul_self_of_norm_map hO)
  have := congrFun (congrFun h a) b
  simpa [Matrix.mul_apply, Matrix.transpose_apply, toMatrix, Matrix.one_apply] using this

theorem det_eq_toMatrix_det (O : RealFourSpace →L[ℝ] RealFourSpace) : O.det = (toMatrix O).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  congr 1

theorem abs_det_eq_one_of_norm_map {O : RealFourSpace →L[ℝ] RealFourSpace} (hO : ∀ v, ‖O v‖ = ‖v‖) : |O.det| = 1 := by
  have h := congrArg Matrix.det (toMatrix_transpose_mul_self_of_norm_map hO)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [det_eq_toMatrix_det]
  have h2 : |(toMatrix O).det| ^ 2 = 1 := by rw [sq_abs, sq, h]
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by norm_num)).1 h2

end AffineRescalingCovariantDeriv
end MonopoleEquations
