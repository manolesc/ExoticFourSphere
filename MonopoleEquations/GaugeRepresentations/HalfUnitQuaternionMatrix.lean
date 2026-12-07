import MonopoleEquations.GaugeRepresentations.TrifundamentalFactorSwapMatrix
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace TrifundamentalFactorSwap

def halfUnitQuaternionMatrix : Fin 4 → Fin 4 → ℍ := ![![quaternionMk (1/2) 0 0 0, quaternionMk 0 (-1/2) 0 0, quaternionMk 0 0 (-1/2) 0, quaternionMk 0 0 0 (-1/2)],
    ![quaternionMk 0 (1/2) 0 0, quaternionMk (1/2) 0 0 0, quaternionMk 0 0 0 (-1/2), quaternionMk 0 0 (1/2) 0],
    ![quaternionMk 0 0 (1/2) 0, quaternionMk 0 0 0 (1/2), quaternionMk (1/2) 0 0 0, quaternionMk 0 (-1/2) 0 0],
    ![quaternionMk 0 0 0 (1/2), quaternionMk 0 0 (-1/2) 0, quaternionMk 0 (1/2) 0 0, quaternionMk (1/2) 0 0 0]]

set_option maxHeartbeats 1600000 in
theorem trifundamentalMatrix_eq_halfUnitQuaternionMatrix : trifundamentalMatrix = halfUnitQuaternionMatrix := by
  funext m n
  fin_cases m <;> fin_cases n <;> ext <;> simp [trifundamentalMatrix, halfUnitQuaternionMatrix, quaternionCoords, quaternionBasis, imaginaryUnits, Fin.sum_univ_four, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> norm_num

theorem swapFirstSecondFactor_eq_action_halfUnitQuaternionMatrix : swapFirstSecondFactor = QuaternionInnerProductSpace.rightMatrixAction halfUnitQuaternionMatrix := by rw [swapFirstSecondFactor_eq_action_trifundamentalMatrix, trifundamentalMatrix_eq_halfUnitQuaternionMatrix]

end TrifundamentalFactorSwap
end MonopoleEquations
