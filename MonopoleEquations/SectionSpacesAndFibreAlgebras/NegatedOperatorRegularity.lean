import MonopoleEquations.SectionSpacesAndFibreAlgebras.GeometricThickening
import MonopoleEquations.BundlePairOrientation.OrientationSignProperties
import MonopoleEquations.LinearizationLimits.DeformationOperatorEstimates
open scoped Quaternion Topology RealInnerProductSpace ContDiff Manifold
open Filter Set
noncomputable section
namespace MonopoleEquations
namespace ChiralAdjointCoefficients

section
variable {S S' : Type} [AddCommGroup S] [Module ℝ S] [AddCommGroup S'] [Module ℝ S']

theorem index_neg (P : S →ₗ[ℝ] S') : InnerProductScale.algebraicIndex (-P) = InnerProductScale.algebraicIndex P := by
  unfold InnerProductScale.algebraicIndex
  rw [LinearMap.ker_neg, LinearMap.range_neg]

theorem scaleNorm_neg (σ : InnerProductScale S) (k : ℕ) (u : S) : σ.levelNorm k (-u) = σ.levelNorm k u := by
  simp [InnerProductScale.levelNorm]

theorem isBoundedLinear_neg {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'} (h : σ.IsBoundedLinear σ' j k P) :
    σ.IsBoundedLinear σ' j k (-P) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, fun u => by rw [LinearMap.neg_apply, scaleNorm_neg]; exact hC u⟩

theorem extension_neg (hE : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {j k : ℕ} {P : S →ₗ[ℝ] S'}
    (h : σ.IsBoundedLinear σ' j k P) : σ.continuousExtension σ' j k (-P) = -σ.continuousExtension σ' j k P := by
  have h1 := (hE S σ S' σ' j k).2.2.2.2.2.2.2.1 P h
  refine ((hE S σ S' σ' j k).2.2.2.2.2.2.2.2.2.1 (-P) (-σ.continuousExtension σ' j k P) fun u => ?_).2
  rw [neg_apply, h1, LinearMap.neg_apply, map_neg]

theorem hasFiniteIndex_neg_and_index_neg {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {T : E →L[ℝ] F} (h : IsFiniteIndex T) : IsFiniteIndex (-T) ∧ index (-T) = index T := by
  have hk : (-T).ker = T.ker := by
    ext x; simp
  have hr : (-T).range = T.range := by
    ext y; constructor
    · rintro ⟨x, rfl⟩; exact ⟨-x, by simp⟩
    · rintro ⟨x, rfl⟩; exact ⟨-x, by simp⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hk]; exact h.finiteDimensional_ker
  · rw [hr]; exact h.isClosed_range
  · rw [hr]; exact h.finiteDimensional_cokernel
  · unfold index; rw [hk, hr]

theorem hasEllipticRegularity_neg (hE : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {d : ℕ} {P : S →ₗ[ℝ] S'}
    (h : InnerProductScale.HasEllipticRegularity σ σ' d P) : InnerProductScale.HasEllipticRegularity σ σ' d (-P) := by
  refine ⟨fun k => isBoundedLinear_neg (h.isBoundedLinear k), fun k => ?_, fun k x y hxy => ?_⟩
  · rw [extension_neg hE (h.isBoundedLinear k), index_neg]
    obtain ⟨h1, h2⟩ := hasFiniteIndex_neg_and_index_neg (h.isFiniteIndex_and_index_eq k).1
    exact ⟨h1, h2.trans (h.isFiniteIndex_and_index_eq k).2⟩
  · rw [extension_neg hE (h.isBoundedLinear k), neg_apply] at hxy
    exact h.exists_inclusion_eq_of_extension_eq_inclusion k x (-y) (by rw [map_neg, ← hxy, neg_neg])

theorem hasEllipticRegularity_of_neg (hE : ContinuousExtensionProperties) {σ : InnerProductScale S} {σ' : InnerProductScale S'} {d : ℕ} {P : S →ₗ[ℝ] S'}
    (h : InnerProductScale.HasEllipticRegularity σ σ' d (-P)) : InnerProductScale.HasEllipticRegularity σ σ' d P := by
  have := hasEllipticRegularity_neg hE h
  rwa [neg_neg] at this
end

end ChiralAdjointCoefficients
end MonopoleEquations
