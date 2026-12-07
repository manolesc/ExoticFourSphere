import MonopoleEquations.BundlePairOrientation.OrthogonalSumMatrixEntry
import MonopoleEquations.GaugeRepresentations.QuaternionicRepresentationFacts
open scoped Quaternion RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations
namespace StandardCoordinateCocycle

theorem bifundamentalMatrix_one_eq_matrixEntry_smul_star (p g : ℍ) (i j : BifundamentalIndex) :
    bifundamentalMatrix p g 1 i j = coordinateMatrixEntry selfDualPairIsometry (orthogonalSumMap (selfDualTensorMap g 1) (selfDualTensorMap g 1)) j i • star p := by
  rw [matrixEntry_selfDualPairIsometry_orthogonalSumMap]
  simp only [bifundamentalMatrix, complexMulMatrix_one]
  rcases i with ⟨i1, i2⟩
  rcases j with ⟨j1, j2⟩
  fin_cases i1 <;> fin_cases j1 <;> simp [selfDualTensorMap_single_apply]

theorem bifundamentalConjSign_eq_matrixEntry (i j : BifundamentalIndex) : bifundamentalConjSign i j = ((coordinateMatrixEntry selfDualPairIsometry (orthogonalSumMap 1 (-1)) j i : ℝ) : ℍ) := by
  rw [matrixEntry_selfDualPairIsometry_orthogonalSumMap]
  rcases i with ⟨i1, i2⟩
  rcases j with ⟨j1, j2⟩
  fin_cases i1 <;> fin_cases j1 <;> (by_cases h : i2 = j2 <;> simp [bifundamentalConjSign, PiLp.single_apply, h])

theorem orthogonalSumMap_one {W W₁ : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁] :
    orthogonalSumMap (1 : W →L[ℝ] W) (1 : W₁ →L[ℝ] W₁) = 1 := by
  ext w <;> rfl

section
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {W₁ W₂ : Type} [NormedAddCommGroup W₁] [InnerProductSpace ℝ W₁]
  [NormedAddCommGroup W₂] [InnerProductSpace ℝ W₂]
  (e₁ : W₁ ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (e₂ : W₂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ)
  (f : W₁ →L[ℝ] W₁) (g : W₂ →L[ℝ] W₂)
theorem blockDiagonal_eq_matrixEntry_smul_star (M : ι → ι → ℍ) (N : κ → κ → ℍ) (p : ℍ)
    (hM : ∀ i j, M i j = coordinateMatrixEntry e₁ f j i • star p) (hN : ∀ i j, N i j = coordinateMatrixEntry e₂ g j i • star p) :
    ∀ i j, blockDiagonal M N i j = coordinateMatrixEntry (orthogonalSumLinearIsometryEquiv e₁ e₂) (orthogonalSumMap f g) j i • star p := by
  rintro (i | i) (j | j)
  · rw [matrixEntry_orthogonalSumMap_inl_inl]; exact hM i j
  · rw [matrixEntry_orthogonalSumMap_inr_inl]; simp [blockDiagonal]
  · rw [matrixEntry_orthogonalSumMap_inl_inr]; simp [blockDiagonal]
  · rw [matrixEntry_orthogonalSumMap_inr_inr]; exact hN i j
theorem blockDiagonal_eq_coe_matrixEntry (M : ι → ι → ℍ) (N : κ → κ → ℍ)
    (hM : ∀ i j, M i j = ((coordinateMatrixEntry e₁ f j i : ℝ) : ℍ)) (hN : ∀ i j, N i j = ((coordinateMatrixEntry e₂ g j i : ℝ) : ℍ)) :
    ∀ i j, blockDiagonal M N i j = ((coordinateMatrixEntry (orthogonalSumLinearIsometryEquiv e₁ e₂) (orthogonalSumMap f g) j i : ℝ) : ℍ) := by
  rintro (i | i) (j | j)
  · rw [matrixEntry_orthogonalSumMap_inl_inl]; exact hM i j
  · rw [matrixEntry_orthogonalSumMap_inr_inl]; simp [blockDiagonal]
  · rw [matrixEntry_orthogonalSumMap_inl_inr]; simp [blockDiagonal]
  · rw [matrixEntry_orthogonalSumMap_inr_inr]; exact hN i j
end

theorem realMatrixAction_conj_eq_rightMatrixAction {ι : Type} [Fintype ι] [DecidableEq ι] {W : Type} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (e : W ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (l : W →L[ℝ] W) :
    QuaternionInnerProductSpace.realMatrixAction (linearIsometryEquivCLM e ∘L l ∘L linearIsometryEquivCLM e.symm) = QuaternionInnerProductSpace.rightMatrixAction fun i j => ((coordinateMatrixEntry e l j i : ℝ) : ℍ) := rfl

theorem rightMatrixAction_identityMatrix {ι : Type} [Fintype ι] [DecidableEq ι] :
    QuaternionInnerProductSpace.rightMatrixAction (fun i j : ι => (((if i = j then 1 else 0 : ℝ)) : ℍ)) = 1 := by
  ext1 v; ext1 i
  rw [QuaternionInnerProductSpace.rightMatrixAction_apply]
  simp only [apply_ite (fun r : ℝ => (r : ℍ)), Quaternion.coe_one, Quaternion.coe_zero, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

end StandardCoordinateCocycle
end MonopoleEquations
