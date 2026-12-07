import MonopoleEquations.ProductDecompositionDegree.OrthogonalSumConstantBundleMaps
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
noncomputable section
namespace MonopoleEquations.CompletedSpaceSplitting
open MonopoleEquations

section
variable {L L₁ L₂ U U₁ U₃ : Type} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [NormedAddCommGroup L₁] [InnerProductSpace ℝ L₁] [NormedAddCommGroup L₂] [InnerProductSpace ℝ L₂]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup U₁] [InnerProductSpace ℝ U₁]
  [NormedAddCommGroup U₃] [InnerProductSpace ℝ U₃]
  (p₁ : L →L[ℝ] L₁) (p₂ : L →L[ℝ] L₂) (i₁ : L₁ →L[ℝ] L) (i₂ : L₂ →L[ℝ] L)
  (q₁ : U →L[ℝ] U₁) (q₃ : U →L[ℝ] U₃) (j₁ : U₁ →L[ℝ] U) (j₃ : U₃ →L[ℝ] U)

theorem oneFormMap_orthogonalSum_inclusion_projection_add_eq (hs : ∀ ξ, i₁ (p₁ ξ) + i₂ (p₂ ξ) = ξ) (hu : ∀ v, j₁ (q₁ v) + j₃ (q₃ v) = v)
    (w : OrthogonalSum (CotangentTensor L) U) : orthogonalSumMap (oneFormMap i₁) j₁ (orthogonalSumMap (oneFormMap p₁) q₁ w) + orthogonalSumProd (oneFormMap i₂) 0 ((oneFormMap p₂ ∘L orthogonalSumFst _ _) w) +
      orthogonalSumProd 0 j₃ ((q₃ ∘L orthogonalSumSnd _ _) w) = w := by
  refine orthogonalSum_ext ?_ ?_
  · refine PiLp.ext fun i => ?_
    simp [orthogonalSumMap, oneFormMap, cotangentTensorMap_one_apply, hs]
  · simp [orthogonalSumMap, hu]

theorem selfDualTensorMap_orthogonalSum_inclusion_projection_add_eq (hs : ∀ ξ, i₁ (p₁ ξ) + i₂ (p₂ ξ) = ξ) (hu : ∀ v, j₁ (q₁ v) + j₃ (q₃ v) = v)
    (w : OrthogonalSum (SelfDualTensor L) U) : orthogonalSumMap (selfDualTensorMap 1 i₁) j₁ (orthogonalSumMap (selfDualTensorMap 1 p₁) q₁ w) +
      orthogonalSumProd (selfDualTensorMap 1 i₂) 0 ((selfDualTensorMap 1 p₂ ∘L orthogonalSumFst _ _) w) + orthogonalSumProd 0 j₃ ((q₃ ∘L orthogonalSumSnd _ _) w) = w := by
  refine orthogonalSum_ext ?_ ?_
  · refine PiLp.ext fun i => ?_
    simp [orthogonalSumMap, selfDualTensorMap_one_apply, hs]
  · simp [orthogonalSumMap, hu]

variable (h11 : ∀ ξ, p₁ (i₁ ξ) = ξ) (h12 : ∀ c, p₁ (i₂ c) = 0) (h21 : ∀ ξ, p₂ (i₁ ξ) = 0)
  (h22 : ∀ c, p₂ (i₂ c) = c) (g11 : ∀ v, q₁ (j₁ v) = v) (g13 : ∀ v, q₁ (j₃ v) = 0)
  (g31 : ∀ v, q₃ (j₁ v) = 0) (g33 : ∀ v, q₃ (j₃ v) = v)

include h11 h12 h21 h22 g11 g13 g31 g33 in
theorem oneFormMap_orthogonalSum_projection_inclusion_eq :
    (∀ w, orthogonalSumMap (oneFormMap p₁) q₁ (orthogonalSumMap (oneFormMap i₁) j₁ w) = w) ∧ (∀ w, orthogonalSumMap (oneFormMap p₁) q₁ (orthogonalSumProd (oneFormMap i₂) 0 w) = 0) ∧
    (∀ w, orthogonalSumMap (oneFormMap p₁) q₁ (orthogonalSumProd 0 j₃ w) = 0) ∧ (∀ w, (oneFormMap p₂ ∘L orthogonalSumFst _ U) (orthogonalSumMap (oneFormMap i₁) j₁ w) = 0) ∧
    (∀ w, (oneFormMap p₂ ∘L orthogonalSumFst _ U) (orthogonalSumProd (oneFormMap i₂) 0 w) = w) ∧ (∀ w, (oneFormMap p₂ ∘L orthogonalSumFst _ U) (orthogonalSumProd 0 j₃ w) = 0) ∧
    (∀ w, (q₃ ∘L orthogonalSumSnd (CotangentTensor L) _) (orthogonalSumMap (oneFormMap i₁) j₁ w) = 0) ∧
    (∀ w, (q₃ ∘L orthogonalSumSnd (CotangentTensor L) _) (orthogonalSumProd (oneFormMap i₂) 0 w) = 0) ∧ (∀ w, (q₃ ∘L orthogonalSumSnd (CotangentTensor L) _) (orthogonalSumProd 0 j₃ w) = w) := by
  refine ⟨fun w => orthogonalSum_ext (PiLp.ext fun i => ?_) ?_, fun w => orthogonalSum_ext (PiLp.ext fun i => ?_) ?_,
    fun w => orthogonalSum_ext (PiLp.ext fun i => ?_) ?_, fun w => PiLp.ext fun i => ?_, fun w => PiLp.ext fun i => ?_,
    fun w => PiLp.ext fun i => ?_, fun w => ?_, fun w => ?_, fun w => ?_⟩ <;>
  simp [orthogonalSumMap, oneFormMap, cotangentTensorMap_one_apply, h11, h12, h21, h22, g11, g13, g31, g33]

include h11 h12 h21 h22 g11 g13 g31 g33 in
theorem selfDualTensorMap_orthogonalSum_projection_inclusion_eq :
    (∀ w, orthogonalSumMap (selfDualTensorMap 1 p₁) q₁ (orthogonalSumMap (selfDualTensorMap 1 i₁) j₁ w) = w) ∧
    (∀ w, orthogonalSumMap (selfDualTensorMap 1 p₁) q₁ (orthogonalSumProd (selfDualTensorMap 1 i₂) 0 w) = 0) ∧
    (∀ w, orthogonalSumMap (selfDualTensorMap 1 p₁) q₁ (orthogonalSumProd 0 j₃ w) = 0) ∧ (∀ w, (selfDualTensorMap 1 p₂ ∘L orthogonalSumFst _ U) (orthogonalSumMap (selfDualTensorMap 1 i₁) j₁ w) = 0) ∧
    (∀ w, (selfDualTensorMap 1 p₂ ∘L orthogonalSumFst _ U) (orthogonalSumProd (selfDualTensorMap 1 i₂) 0 w) = w) ∧
    (∀ w, (selfDualTensorMap 1 p₂ ∘L orthogonalSumFst _ U) (orthogonalSumProd 0 j₃ w) = 0) ∧
    (∀ w, (q₃ ∘L orthogonalSumSnd (SelfDualTensor L) _) (orthogonalSumMap (selfDualTensorMap 1 i₁) j₁ w) = 0) ∧
    (∀ w, (q₃ ∘L orthogonalSumSnd (SelfDualTensor L) _) (orthogonalSumProd (selfDualTensorMap 1 i₂) 0 w) = 0) ∧
    (∀ w, (q₃ ∘L orthogonalSumSnd (SelfDualTensor L) _) (orthogonalSumProd 0 j₃ w) = w) := by
  refine ⟨fun w => orthogonalSum_ext (PiLp.ext fun i => ?_) ?_, fun w => orthogonalSum_ext (PiLp.ext fun i => ?_) ?_,
    fun w => orthogonalSum_ext (PiLp.ext fun i => ?_) ?_, fun w => PiLp.ext fun i => ?_, fun w => PiLp.ext fun i => ?_,
    fun w => PiLp.ext fun i => ?_, fun w => ?_, fun w => ?_, fun w => ?_⟩ <;>
  simp [orthogonalSumMap, selfDualTensorMap_one_apply, h11, h12, h21, h22, g11, g13, g31, g33]

end
end MonopoleEquations.CompletedSpaceSplitting
