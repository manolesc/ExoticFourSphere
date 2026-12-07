import MonopoleEquations.GaugeRepresentations.ExplicitMomentMaps
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace TrifundamentalMomentMatrices

def quaternionTupleCoords (A : Fin 4 → ℍ) : Fin 4 → Fin 4 → ℝ := fun m c => quaternionCoords (A m) c
def rotationMatrixSum (x : Fin 4 → Fin 4 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![x 0 0^2 + x 0 1^2 - x 0 2^2 - x 0 3^2 + x 1 0^2 + x 1 1^2 - x 1 2^2 - x 1 3^2 + x 2 0^2 + x 2 1^2 - x 2 2^2 - x 2 3^2 + x 3 0^2 + x 3 1^2 - x 3 2^2 - x 3 3^2,
    -2*x 0 0*x 0 3 + 2*x 0 1*x 0 2 - 2*x 1 0*x 1 3 + 2*x 1 1*x 1 2 - 2*x 2 0*x 2 3 + 2*x 2 1*x 2 2 - 2*x 3 0*x 3 3 + 2*x 3 1*x 3 2,
    2*x 0 0*x 0 2 + 2*x 0 1*x 0 3 + 2*x 1 0*x 1 2 + 2*x 1 1*x 1 3 + 2*x 2 0*x 2 2 + 2*x 2 1*x 2 3 + 2*x 3 0*x 3 2 + 2*x 3 1*x 3 3],
  ![2*x 0 0*x 0 3 + 2*x 0 1*x 0 2 + 2*x 1 0*x 1 3 + 2*x 1 1*x 1 2 + 2*x 2 0*x 2 3 + 2*x 2 1*x 2 2 + 2*x 3 0*x 3 3 + 2*x 3 1*x 3 2,
    x 0 0^2 - x 0 1^2 + x 0 2^2 - x 0 3^2 + x 1 0^2 - x 1 1^2 + x 1 2^2 - x 1 3^2 + x 2 0^2 - x 2 1^2 + x 2 2^2 - x 2 3^2 + x 3 0^2 - x 3 1^2 + x 3 2^2 - x 3 3^2,
    -2*x 0 0*x 0 1 + 2*x 0 2*x 0 3 - 2*x 1 0*x 1 1 + 2*x 1 2*x 1 3 - 2*x 2 0*x 2 1 + 2*x 2 2*x 2 3 - 2*x 3 0*x 3 1 + 2*x 3 2*x 3 3],
  ![-2*x 0 0*x 0 2 + 2*x 0 1*x 0 3 - 2*x 1 0*x 1 2 + 2*x 1 1*x 1 3 - 2*x 2 0*x 2 2 + 2*x 2 1*x 2 3 - 2*x 3 0*x 3 2 + 2*x 3 1*x 3 3,
    2*x 0 0*x 0 1 + 2*x 0 2*x 0 3 + 2*x 1 0*x 1 1 + 2*x 1 2*x 1 3 + 2*x 2 0*x 2 1 + 2*x 2 2*x 2 3 + 2*x 3 0*x 3 1 + 2*x 3 2*x 3 3,
    x 0 0^2 - x 0 1^2 - x 0 2^2 + x 0 3^2 + x 1 0^2 - x 1 1^2 - x 1 2^2 + x 1 3^2 + x 2 0^2 - x 2 1^2 - x 2 2^2 + x 2 3^2 + x 3 0^2 - x 3 1^2 - x 3 2^2 + x 3 3^2]]
def mixedRotationMatrixSum (x : Fin 4 → Fin 4 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![2*x 0 0*x 1 1 - 2*x 0 1*x 1 0 + 2*x 0 2*x 1 3 - 2*x 0 3*x 1 2 + 2*x 2 0*x 3 1 - 2*x 2 1*x 3 0 + 2*x 2 2*x 3 3 - 2*x 2 3*x 3 2,
    2*x 0 0*x 2 1 - 2*x 0 1*x 2 0 + 2*x 0 2*x 2 3 - 2*x 0 3*x 2 2 - 2*x 1 0*x 3 1 + 2*x 1 1*x 3 0 - 2*x 1 2*x 3 3 + 2*x 1 3*x 3 2,
    2*x 0 0*x 3 1 - 2*x 0 1*x 3 0 + 2*x 0 2*x 3 3 - 2*x 0 3*x 3 2 + 2*x 1 0*x 2 1 - 2*x 1 1*x 2 0 + 2*x 1 2*x 2 3 - 2*x 1 3*x 2 2],
  ![2*x 0 0*x 1 2 - 2*x 0 1*x 1 3 - 2*x 0 2*x 1 0 + 2*x 0 3*x 1 1 + 2*x 2 0*x 3 2 - 2*x 2 1*x 3 3 - 2*x 2 2*x 3 0 + 2*x 2 3*x 3 1,
    2*x 0 0*x 2 2 - 2*x 0 1*x 2 3 - 2*x 0 2*x 2 0 + 2*x 0 3*x 2 1 - 2*x 1 0*x 3 2 + 2*x 1 1*x 3 3 + 2*x 1 2*x 3 0 - 2*x 1 3*x 3 1,
    2*x 0 0*x 3 2 - 2*x 0 1*x 3 3 - 2*x 0 2*x 3 0 + 2*x 0 3*x 3 1 + 2*x 1 0*x 2 2 - 2*x 1 1*x 2 3 - 2*x 1 2*x 2 0 + 2*x 1 3*x 2 1],
  ![2*x 0 0*x 1 3 + 2*x 0 1*x 1 2 - 2*x 0 2*x 1 1 - 2*x 0 3*x 1 0 + 2*x 2 0*x 3 3 + 2*x 2 1*x 3 2 - 2*x 2 2*x 3 1 - 2*x 2 3*x 3 0,
    2*x 0 0*x 2 3 + 2*x 0 1*x 2 2 - 2*x 0 2*x 2 1 - 2*x 0 3*x 2 0 - 2*x 1 0*x 3 3 - 2*x 1 1*x 3 2 + 2*x 1 2*x 3 1 + 2*x 1 3*x 3 0,
    2*x 0 0*x 3 3 + 2*x 0 1*x 3 2 - 2*x 0 2*x 3 1 - 2*x 0 3*x 3 0 + 2*x 1 0*x 2 3 + 2*x 1 1*x 2 2 - 2*x 1 2*x 2 1 - 2*x 1 3*x 2 0]]
def mixedRotationMatrixDiff (x : Fin 4 → Fin 4 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![-2*x 0 0*x 1 1 + 2*x 0 1*x 1 0 - 2*x 0 2*x 1 3 + 2*x 0 3*x 1 2 + 2*x 2 0*x 3 1 - 2*x 2 1*x 3 0 + 2*x 2 2*x 3 3 - 2*x 2 3*x 3 2,
    -2*x 0 0*x 2 1 + 2*x 0 1*x 2 0 - 2*x 0 2*x 2 3 + 2*x 0 3*x 2 2 - 2*x 1 0*x 3 1 + 2*x 1 1*x 3 0 - 2*x 1 2*x 3 3 + 2*x 1 3*x 3 2,
    -2*x 0 0*x 3 1 + 2*x 0 1*x 3 0 - 2*x 0 2*x 3 3 + 2*x 0 3*x 3 2 + 2*x 1 0*x 2 1 - 2*x 1 1*x 2 0 + 2*x 1 2*x 2 3 - 2*x 1 3*x 2 2],
  ![-2*x 0 0*x 1 2 + 2*x 0 1*x 1 3 + 2*x 0 2*x 1 0 - 2*x 0 3*x 1 1 + 2*x 2 0*x 3 2 - 2*x 2 1*x 3 3 - 2*x 2 2*x 3 0 + 2*x 2 3*x 3 1,
    -2*x 0 0*x 2 2 + 2*x 0 1*x 2 3 + 2*x 0 2*x 2 0 - 2*x 0 3*x 2 1 - 2*x 1 0*x 3 2 + 2*x 1 1*x 3 3 + 2*x 1 2*x 3 0 - 2*x 1 3*x 3 1,
    -2*x 0 0*x 3 2 + 2*x 0 1*x 3 3 + 2*x 0 2*x 3 0 - 2*x 0 3*x 3 1 + 2*x 1 0*x 2 2 - 2*x 1 1*x 2 3 - 2*x 1 2*x 2 0 + 2*x 1 3*x 2 1],
  ![-2*x 0 0*x 1 3 - 2*x 0 1*x 1 2 + 2*x 0 2*x 1 1 + 2*x 0 3*x 1 0 + 2*x 2 0*x 3 3 + 2*x 2 1*x 3 2 - 2*x 2 2*x 3 1 - 2*x 2 3*x 3 0,
    -2*x 0 0*x 2 3 - 2*x 0 1*x 2 2 + 2*x 0 2*x 2 1 + 2*x 0 3*x 2 0 - 2*x 1 0*x 3 3 - 2*x 1 1*x 3 2 + 2*x 1 2*x 3 1 + 2*x 1 3*x 3 0,
    -2*x 0 0*x 3 3 - 2*x 0 1*x 3 2 + 2*x 0 2*x 3 1 + 2*x 0 3*x 3 0 + 2*x 1 0*x 2 3 + 2*x 1 1*x 2 2 - 2*x 1 2*x 2 1 - 2*x 1 3*x 2 0]]
def conjugateMixedRotationMatrix (x : Fin 4 → Fin 4 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  ![![-2*x 0 0*x 1 1 + 2*x 0 1*x 1 0 + 2*x 0 2*x 1 3 - 2*x 0 3*x 1 2 - 2*x 2 0*x 3 1 + 2*x 2 1*x 3 0 + 2*x 2 2*x 3 3 - 2*x 2 3*x 3 2,
    -2*x 0 0*x 2 1 + 2*x 0 1*x 2 0 + 2*x 0 2*x 2 3 - 2*x 0 3*x 2 2 + 2*x 1 0*x 3 1 - 2*x 1 1*x 3 0 - 2*x 1 2*x 3 3 + 2*x 1 3*x 3 2,
    -2*x 0 0*x 3 1 + 2*x 0 1*x 3 0 + 2*x 0 2*x 3 3 - 2*x 0 3*x 3 2 - 2*x 1 0*x 2 1 + 2*x 1 1*x 2 0 + 2*x 1 2*x 2 3 - 2*x 1 3*x 2 2],
  ![-2*x 0 0*x 1 2 - 2*x 0 1*x 1 3 + 2*x 0 2*x 1 0 + 2*x 0 3*x 1 1 - 2*x 2 0*x 3 2 - 2*x 2 1*x 3 3 + 2*x 2 2*x 3 0 + 2*x 2 3*x 3 1,
    -2*x 0 0*x 2 2 - 2*x 0 1*x 2 3 + 2*x 0 2*x 2 0 + 2*x 0 3*x 2 1 + 2*x 1 0*x 3 2 + 2*x 1 1*x 3 3 - 2*x 1 2*x 3 0 - 2*x 1 3*x 3 1,
    -2*x 0 0*x 3 2 - 2*x 0 1*x 3 3 + 2*x 0 2*x 3 0 + 2*x 0 3*x 3 1 - 2*x 1 0*x 2 2 - 2*x 1 1*x 2 3 + 2*x 1 2*x 2 0 + 2*x 1 3*x 2 1],
  ![-2*x 0 0*x 1 3 + 2*x 0 1*x 1 2 - 2*x 0 2*x 1 1 + 2*x 0 3*x 1 0 - 2*x 2 0*x 3 3 + 2*x 2 1*x 3 2 - 2*x 2 2*x 3 1 + 2*x 2 3*x 3 0,
    -2*x 0 0*x 2 3 + 2*x 0 1*x 2 2 - 2*x 0 2*x 2 1 + 2*x 0 3*x 2 0 + 2*x 1 0*x 3 3 - 2*x 1 1*x 3 2 + 2*x 1 2*x 3 1 - 2*x 1 3*x 3 0,
    -2*x 0 0*x 3 3 + 2*x 0 1*x 3 2 - 2*x 0 2*x 3 1 + 2*x 0 3*x 3 0 - 2*x 1 0*x 2 3 + 2*x 1 1*x 2 2 - 2*x 1 2*x 2 1 + 2*x 1 3*x 2 0]]

theorem inner_eq_re_mul_add_im_mul (a b : ℍ) : ⟪a, b⟫ = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  rw [Quaternion.inner_def]; simp [Quaternion.re_mul]

theorem trifundamentalMomentFirst_eq_rotationMatrixSum (A : Fin 4 → ℍ) : trifundamentalMomentFirst A = rotationMatrixSum (quaternionTupleCoords A) := by
  funext k j
  fin_cases k <;> fin_cases j <;>
    simp [trifundamentalMomentFirst, quaternionMomentMatrix, rotationMatrixSum, quaternionTupleCoords, quaternionCoords, imaginaryUnits, inner_eq_re_mul_add_im_mul, Fin.sum_univ_four] <;> ring

theorem trifundamentalMomentSecond_eq_mixedRotationMatrixSum (A : Fin 4 → ℍ) : trifundamentalMomentSecond A = mixedRotationMatrixSum (quaternionTupleCoords A) := by
  funext k j
  fin_cases k <;> fin_cases j <;>
    simp [trifundamentalMomentSecond, mixedRotationMatrixSum, quaternionTupleCoords, quaternionCoords, imaginaryUnits, quaternionBasis, inner_eq_re_mul_add_im_mul, Fin.sum_univ_four] <;> ring

theorem trifundamentalMomentThird_eq_mixedRotationMatrixDiff (A : Fin 4 → ℍ) : trifundamentalMomentThird A = mixedRotationMatrixDiff (quaternionTupleCoords A) := by
  funext k j
  fin_cases k <;> fin_cases j <;>
    simp [trifundamentalMomentThird, mixedRotationMatrixDiff, quaternionTupleCoords, quaternionCoords, imaginaryUnits, quaternionBasis, inner_eq_re_mul_add_im_mul, Fin.sum_univ_four] <;> ring

end TrifundamentalMomentMatrices
end MonopoleEquations
