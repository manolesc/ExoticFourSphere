import ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory.CriticalPointSecondDerivative
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Determinant

open scoped InnerProductSpace Topology
open Set Filter MeasureTheory

noncomputable section

namespace ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section

variable [CompleteSpace E]

def toDualContinuousLinearEquiv : E ≃L[ℝ] (E →L[ℝ] ℝ) where
  toFun := InnerProductSpace.toDual ℝ E
  invFun := (InnerProductSpace.toDual ℝ E).symm
  map_add' := map_add _
  map_smul' c x := by simp
  left_inv := (InnerProductSpace.toDual ℝ E).symm_apply_apply
  right_inv := (InnerProductSpace.toDual ℝ E).apply_symm_apply
  continuous_toFun := (InnerProductSpace.toDual ℝ E).continuous
  continuous_invFun := (InnerProductSpace.toDual ℝ E).symm.continuous

@[simp] lemma toDualContinuousLinearEquiv_apply_apply (a x : E) : toDualContinuousLinearEquiv a x = ⟪a, x⟫_ℝ := rfl

end

end ClassicalDifferentialTopology.ClassicalTopology.CriticalPointTheory
