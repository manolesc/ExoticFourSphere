import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ClassicalDifferentialTopology.FourByFourIntMatrices

open Matrix

abbrev FourByFourIntMatrix := Matrix (Fin 4) (Fin 4) ℤ

def lowerUnitriangularMatrix : FourByFourIntMatrix := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 1, 1, 0; -1, 0, 0, 1]

end ClassicalDifferentialTopology.FourByFourIntMatrices
