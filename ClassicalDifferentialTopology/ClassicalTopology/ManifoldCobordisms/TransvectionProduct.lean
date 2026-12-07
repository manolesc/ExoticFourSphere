import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Matrix Finset

namespace ClassicalDifferentialTopology.ClassicalTopology.IntegerMatrix

variable {ι κ : Type*} [Fintype κ] [DecidableEq κ]

def mulTransvectionListProd (M : Matrix ι κ ℤ) (L : List (TransvectionStruct κ ℤ)) : Matrix ι κ ℤ :=
  M * (L.map TransvectionStruct.toMatrix).prod

@[simp] lemma mulTransvectionListProd_nil (M : Matrix ι κ ℤ) : mulTransvectionListProd M [] = M := by simp [mulTransvectionListProd]

end ClassicalDifferentialTopology.ClassicalTopology.IntegerMatrix
