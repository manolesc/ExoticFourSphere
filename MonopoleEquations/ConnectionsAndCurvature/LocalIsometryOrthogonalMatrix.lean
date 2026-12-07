import MonopoleEquations.ConnectionsAndCurvature.CurvatureIdentities
import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
open scoped RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace LocalIsometryFrameChange

theorem continuousLinearMap_ext_of_basis_coord {A B : RealFourSpace →L[ℝ] RealFourSpace}
    (h : ∀ j m : Fin 4, A (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) m
      = B (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) m) : A = B := by
  apply ContinuousLinearMap.coe_injective
  apply (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.ext
  intro j
  ext m
  simpa using h j m

theorem continuousLinearMap_apply_eq_sum_basis (L : RealFourSpace →L[ℝ] RealFourSpace) (w : RealFourSpace) (m : Fin 4) :
    L w m = ∑ l, w l * L (EuclideanSpace.single l (1 : ℝ) : RealFourSpace) m := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr w]
  simp [map_sum, map_smul]

theorem inner_eq_sum_mul (v w : RealFourSpace) : ⟪v, w⟫ = ∑ m, v m * w m := by
  simp [PiLp.inner_apply, mul_comm]

theorem columns_orthonormal_of_norm_map {O : RealFourSpace →L[ℝ] RealFourSpace} (hO : ∀ v, ‖O v‖ = ‖v‖) (j k : Fin 4) :
    ∑ m, O (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) m * O (EuclideanSpace.single k (1 : ℝ) : RealFourSpace) m
      = if j = k then 1 else 0 := by
  have h := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℝ) O).1 hO
    (EuclideanSpace.single j (1 : ℝ) : RealFourSpace) (EuclideanSpace.single k (1 : ℝ) : RealFourSpace)
  rw [inner_eq_sum_mul, inner_eq_sum_mul] at h
  rw [h]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, Ne.symm hjk]

def toMatrix (O : RealFourSpace →L[ℝ] RealFourSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun m k => O (EuclideanSpace.single k (1 : ℝ) : RealFourSpace) m

theorem toMatrix_transpose_mul_self_eq_one {O : RealFourSpace →L[ℝ] RealFourSpace} (hO : ∀ v, ‖O v‖ = ‖v‖) : (toMatrix O).transpose * toMatrix O = 1 := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, toMatrix, columns_orthonormal_of_norm_map hO, Matrix.one_apply]

theorem toMatrix_mul_transpose_self_eq_one {O : RealFourSpace →L[ℝ] RealFourSpace} (hO : ∀ v, ‖O v‖ = ‖v‖) : toMatrix O * (toMatrix O).transpose = 1 :=
  mul_eq_one_comm.1 (toMatrix_transpose_mul_self_eq_one hO)

theorem rows_orthonormal_of_norm_map {O : RealFourSpace →L[ℝ] RealFourSpace} (hO : ∀ v, ‖O v‖ = ‖v‖) (m n : Fin 4) :
    ∑ k, O (EuclideanSpace.single k (1 : ℝ) : RealFourSpace) m * O (EuclideanSpace.single k (1 : ℝ) : RealFourSpace) n
      = if m = n then 1 else 0 := by
  have := congrFun (congrFun (toMatrix_mul_transpose_self_eq_one hO) m) n
  simpa [Matrix.mul_apply, toMatrix, Matrix.one_apply] using this

theorem det_eq_toMatrix_det (O : RealFourSpace →L[ℝ] RealFourSpace) : O.det = (toMatrix O).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis]
  congr 1

theorem abs_det_eq_one_of_norm_map {O : RealFourSpace →L[ℝ] RealFourSpace} (hO : ∀ v, ‖O v‖ = ‖v‖) : |O.det| = 1 := by
  have h := congrArg Matrix.det (toMatrix_transpose_mul_self_eq_one hO)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [det_eq_toMatrix_det]
  have : |(toMatrix O).det| ^ 2 = 1 := by rw [sq_abs, sq, h]
  nlinarith [abs_nonneg (toMatrix O).det]

end LocalIsometryFrameChange
end MonopoleEquations
