import Mathlib
open scoped RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace StabilizedOperatorSplitting

theorem orthogonal_le_and_exists_add_mem_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R F : Submodule ℝ E)
    [FiniteDimensional ℝ F] (hF : Fᗮ ≤ R) : Rᗮ ≤ F ∧ ∀ x : E, ∃ r ∈ R, ∃ y ∈ Rᗮ, x = r + y := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  refine ⟨?_, fun x => ?_⟩
  · have h := Submodule.orthogonal_le hF
    rwa [Submodule.orthogonal_orthogonal] at h
  set W : Submodule ℝ E := R ⊓ F
  have : FiniteDimensional ℝ W := Submodule.finiteDimensional_of_le inf_le_right
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  obtain ⟨f, hf, hxf⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := F) x
  obtain ⟨w, hw, hfw⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := W) f
  refine ⟨(x - f) + w, R.add_mem (hF hxf) (Submodule.mem_inf.1 hw).1, f - w, ?_, by abel⟩
  have hyF : f - w ∈ F := F.sub_mem hf (Submodule.mem_inf.1 hw).2
  rw [Submodule.mem_orthogonal]
  intro u hu
  obtain ⟨g, hg, hug⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := F) u
  have hgR : g ∈ R := by
    have := R.sub_mem hu (hF hug)
    simpa using this
  have hgW : g ∈ W := Submodule.mem_inf.2 ⟨hgR, hg⟩
  have h1 : ⟪g, f - w⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hgW hfw
  have h2 : ⟪u - g, f - w⟫ = 0 := Submodule.inner_left_of_mem_orthogonal hyF hug
  have : u = g + (u - g) := by abel
  rw [this, inner_add_left, h1, h2, add_zero]

end StabilizedOperatorSplitting
end MonopoleEquations
