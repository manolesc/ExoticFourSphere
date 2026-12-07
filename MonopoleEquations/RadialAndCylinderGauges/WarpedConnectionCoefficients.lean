import MonopoleEquations.RadialAndCylinderGauges.CovariantDerivativeComponents
import MonopoleEquations.ConnectionsAndCurvature.InducedConnectionCurvature
import MonopoleEquations.ConnectionsAndCurvature.DivergenceCoordinateFormula
open scoped Quaternion RealInnerProductSpace ContDiff Topology
open Filter
noncomputable section
namespace MonopoleEquations
namespace WarpedScalarCurvature
open PlanarFieldEquations

def metricFirstDerivs (m : WarpedMetric) : Fin 6 → ℂ → ℝ := ![derivAlongReal m.logConformalFactor, derivAlongImag m.logConformalFactor, derivAlongReal (logFirstFiberWarp m), derivAlongImag (logFirstFiberWarp m), derivAlongReal (logSecondFiberWarp m), derivAlongImag (logSecondFiberWarp m)]

def structureCoeffs (v : Fin 6 → ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  ![![![0, 0, 0, 0], ![0, -v 2, 0, 0], ![v 1, 0, -v 0, 0], ![0, 0, 0, -v 4]],
    ![![0, v 2, 0, 0], ![0, 0, 0, 0], ![0, v 3, 0, 0], ![0, 0, 0, 0]],
    ![![-v 1, 0, v 0, 0], ![0, -v 3, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, -v 5]],
    ![![0, 0, 0, v 4], ![0, 0, 0, 0], ![0, 0, 0, v 5], ![0, 0, 0, 0]]]

def connectionCoeffs (v : Fin 6 → ℝ) (i j k : Fin 4) : ℝ := (structureCoeffs v i j k - structureCoeffs v i k j - structureCoeffs v j k i) / 2

theorem connectionCoeffs_eq_sum_single (v : Fin 6 → ℝ) (i j k : Fin 4) :
    connectionCoeffs v i j k = ∑ r, v r * connectionCoeffs (Pi.single r 1) i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [connectionCoeffs, structureCoeffs, Fin.sum_univ_succ, Pi.single_apply] <;> ring

theorem sum_curvature_connectionCoeffs_eq (E : ℝ) (A B C : Fin 6 → ℝ) :
    ∑ j : Fin 4, ∑ i : Fin 4, ((![E * (-(A 0) * (E * connectionCoeffs A j j i) + E * connectionCoeffs B j j i), 0,
        E * (-(A 1) * (E * connectionCoeffs A j j i) + E * connectionCoeffs C j j i), 0] : Fin 4 → ℝ) i -
      (![E * (-(A 0) * (E * connectionCoeffs A i j i) + E * connectionCoeffs B i j i), 0,
        E * (-(A 1) * (E * connectionCoeffs A i j i) + E * connectionCoeffs C i j i), 0] : Fin 4 → ℝ) j +
      ∑ n : Fin 4, (E * connectionCoeffs A j j n * (E * connectionCoeffs A i n i) - E * connectionCoeffs A i j n * (E * connectionCoeffs A j n i)) -
      ∑ n : Fin 4, E * structureCoeffs A i j n * (E * connectionCoeffs A n j i)) =
    -2 * E ^ 2 * (B 0 + C 1 + A 2 ^ 2 + A 2 * A 4 + B 2 + A 3 ^ 2 + A 3 * A 5 + C 3 + A 4 ^ 2 + B 4 +
      A 5 ^ 2 + C 5) := by
  simp only [Fin.sum_univ_four, connectionCoeffs, structureCoeffs]
  simp
  ring

end WarpedScalarCurvature
end MonopoleEquations
