import MonopoleEquations.ConnectionsAndCurvature.CovariantDerivativeCongr
import MonopoleEquations.ConnectionsAndCurvature.SelfDualDecompositionIdentities
open scoped Quaternion RealInnerProductSpace ContDiff Topology
noncomputable section
namespace MonopoleEquations
namespace SelfDualFormCurvature

def imagMulBasisCoeff : Fin 3 → Fin 4 → Fin 4 → ℝ := ![![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]], ![![0, 0, 1, 0], ![0, 0, 0, -1], ![-1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]]]

def basisMulStarBasisImCoeff : Fin 4 → Fin 4 → Fin 3 → ℝ := ![![![0, 0, 0], ![-1, 0, 0], ![0, -1, 0], ![0, 0, -1]], ![![1, 0, 0], ![0, 0, 0], ![0, 0, -1], ![0, 1, 0]], ![![0, 1, 0], ![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]], ![![0, 0, 1], ![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]]

def starBasisMulBasisImCoeff : Fin 4 → Fin 4 → Fin 3 → ℝ := ![![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![-1, 0, 0], ![0, 0, 0], ![0, 0, -1], ![0, 1, 0]], ![![0, -1, 0], ![0, 0, 1], ![0, 0, 0], ![-1, 0, 0]], ![![0, 0, -1], ![0, -1, 0], ![1, 0, 0], ![0, 0, 0]]]

def basisMulImagCoeff : Fin 4 → Fin 3 → Fin 4 → ℝ := ![![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]], ![![0, 0, 0, -1], ![-1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]]]

def imagMulImagImCoeff : Fin 3 → Fin 3 → Fin 3 → ℝ := ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]], ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]]

def adBasisMulStarBasisCoeff : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℝ := ![![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, -2], ![0, 2, 0]], ![![0, 0, 2], ![0, 0, 0], ![-2, 0, 0]], ![![0, -2, 0], ![2, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 2], ![0, -2, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, -2, 0], ![2, 0, 0], ![0, 0, 0]], ![![0, 0, -2], ![0, 0, 0], ![2, 0, 0]]], ![![![0, 0, -2], ![0, 0, 0], ![2, 0, 0]], ![![0, 2, 0], ![-2, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, -2], ![0, 2, 0]]], ![![![0, 2, 0], ![-2, 0, 0], ![0, 0, 0]], ![![0, 0, 2], ![0, 0, 0], ![-2, 0, 0]], ![![0, 0, 0], ![0, 0, 2], ![0, -2, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]]

def adStarBasisMulBasisCoeff : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℝ := ![![![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, -2], ![0, 2, 0]], ![![0, 0, 2], ![0, 0, 0], ![-2, 0, 0]], ![![0, -2, 0], ![2, 0, 0], ![0, 0, 0]]], ![![![0, 0, 0], ![0, 0, 2], ![0, -2, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 2, 0], ![-2, 0, 0], ![0, 0, 0]], ![![0, 0, 2], ![0, 0, 0], ![-2, 0, 0]]], ![![![0, 0, -2], ![0, 0, 0], ![2, 0, 0]], ![![0, -2, 0], ![2, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]], ![![0, 0, 0], ![0, 0, 2], ![0, -2, 0]]], ![![![0, 2, 0], ![-2, 0, 0], ![0, 0, 0]], ![![0, 0, -2], ![0, 0, 0], ![2, 0, 0]], ![![0, 0, 0], ![0, 0, -2], ![0, 2, 0]], ![![0, 0, 0], ![0, 0, 0], ![0, 0, 0]]]]

theorem quaternionCoords_imaginaryUnits_mul_quaternionBasis (a : Fin 3) (i j : Fin 4) : quaternionCoords (imaginaryUnits a * quaternionBasis i) j = imagMulBasisCoeff a i j := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [imagMulBasisCoeff, quaternionCoords, imaginaryUnits, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem imCoords_quaternionBasis_mul_star (j l : Fin 4) (a : Fin 3) : imCoords (quaternionBasis j * star (quaternionBasis l)) a = basisMulStarBasisImCoeff j l a := by
  fin_cases j <;> fin_cases l <;> fin_cases a <;>
    simp [basisMulStarBasisImCoeff, imCoords, quaternionBasis, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem imCoords_star_quaternionBasis_mul (i j : Fin 4) (a : Fin 3) : imCoords (star (quaternionBasis i) * quaternionBasis j) a = starBasisMulBasisImCoeff i j a := by
  fin_cases i <;> fin_cases j <;> fin_cases a <;>
    simp [starBasisMulBasisImCoeff, imCoords, quaternionBasis, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem quaternionCoords_quaternionBasis_mul_imaginaryUnits (i : Fin 4) (a : Fin 3) (j : Fin 4) : quaternionCoords (quaternionBasis i * imaginaryUnits a) j = basisMulImagCoeff i a j := by
  fin_cases i <;> fin_cases a <;> fin_cases j <;>
    simp [basisMulImagCoeff, quaternionCoords, imaginaryUnits, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

theorem imCoords_imaginaryUnits_mul (a c f : Fin 3) : imCoords (imaginaryUnits a * imaginaryUnits c) f = imagMulImagImCoeff a c f := by
  fin_cases a <;> fin_cases c <;> fin_cases f <;>
    simp [imagMulImagImCoeff, imCoords, imaginaryUnits, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]

def adjointActionCoord (a b : Fin 3) : ℍ →L[ℝ] ℝ :=
  innerSL ℝ (imaginaryUnits a) ∘L ((ContinuousLinearMap.mul ℝ ℍ).flip (imaginaryUnits b) - ContinuousLinearMap.mul ℝ ℍ (imaginaryUnits b))

theorem adjointActionCoord_apply (a b : Fin 3) (p : ℍ) : adjointActionCoord a b p = imCoords (p * imaginaryUnits b - imaginaryUnits b * p) a := by
  simp [adjointActionCoord, QuaternionicConnectionTensor.imCoords_eq_inner, inner_sub_right]

theorem imCoords_commutator_sub_eq_commutator_commutator (p q : ℍ) (a c : Fin 3) :
    ∑ b, imCoords (p * imaginaryUnits b - imaginaryUnits b * p) a * imCoords (q * imaginaryUnits c - imaginaryUnits c * q) b -
      ∑ b, imCoords (q * imaginaryUnits b - imaginaryUnits b * q) a * imCoords (p * imaginaryUnits c - imaginaryUnits c * p) b =
    imCoords ((p * q - q * p) * imaginaryUnits c - imaginaryUnits c * (p * q - q * p)) a := by
  fin_cases a <;> fin_cases c <;>
    simp [imCoords, imaginaryUnits, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] <;> ring

theorem imCoords_commutator_basisMulStarBasis (k l : Fin 4) (a b : Fin 3) :
    imCoords (quaternionBasis l * star (quaternionBasis k) * imaginaryUnits b - imaginaryUnits b * (quaternionBasis l * star (quaternionBasis k))) a = adBasisMulStarBasisCoeff k l a b := by
  fin_cases k <;> fin_cases l <;> fin_cases a <;> fin_cases b <;>
    simp [adBasisMulStarBasisCoeff, imCoords, imaginaryUnits, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> norm_num

theorem imCoords_commutator_starBasisMulBasis (k l : Fin 4) (a b : Fin 3) :
    imCoords (star (quaternionBasis k) * quaternionBasis l * imaginaryUnits b - imaginaryUnits b * (star (quaternionBasis k) * quaternionBasis l)) a = adStarBasisMulBasisCoeff k l a b := by
  fin_cases k <;> fin_cases l <;> fin_cases a <;> fin_cases b <;>
    simp [adStarBasisMulBasisCoeff, imCoords, imaginaryUnits, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> norm_num

def soFourToSpOnePlus (A : Fin 4 → Fin 4 → ℝ) : ℍ := ∑ j, ∑ k, (A j k / 4) • (quaternionBasis k * star (quaternionBasis j))

def soFourToSpOneMinus (A : Fin 4 → Fin 4 → ℝ) : ℍ := -∑ j, ∑ k, (A j k / 4) • (star (quaternionBasis j) * quaternionBasis k)

theorem soFourToSpOnePlus_commutator (A B : Fin 4 → Fin 4 → ℝ) (hA : ∀ j k, A k j = -A j k) (hB : ∀ j k, B k j = -B j k) :
    soFourToSpOnePlus (fun k l => ∑ m, (B k m * A m l - A k m * B m l)) = soFourToSpOnePlus A * soFourToSpOnePlus B - soFourToSpOnePlus B * soFourToSpOnePlus A := by
  have a0 : A 0 0 = 0 := by linarith [hA 0 0]
  have a1 : A 1 1 = 0 := by linarith [hA 1 1]
  have a2 : A 2 2 = 0 := by linarith [hA 2 2]
  have a3 : A 3 3 = 0 := by linarith [hA 3 3]
  have b0 : B 0 0 = 0 := by linarith [hB 0 0]
  have b1 : B 1 1 = 0 := by linarith [hB 1 1]
  have b2 : B 2 2 = 0 := by linarith [hB 2 2]
  have b3 : B 3 3 = 0 := by linarith [hB 3 3]
  ext <;> simp [soFourToSpOnePlus, Fin.sum_univ_four, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, hA 0 1, hB 0 1, hA 0 2, hB 0 2, hA 0 3, hB 0 3, hA 1 2, hB 1 2, hA 1 3, hB 1 3, hA 2 3, hB 2 3, a0, a1, a2, a3, b0, b1, b2, b3] <;> ring

theorem soFourToSpOneMinus_commutator (A B : Fin 4 → Fin 4 → ℝ) (hA : ∀ j k, A k j = -A j k) (hB : ∀ j k, B k j = -B j k) :
    soFourToSpOneMinus (fun k l => ∑ m, (B k m * A m l - A k m * B m l)) = soFourToSpOneMinus A * soFourToSpOneMinus B - soFourToSpOneMinus B * soFourToSpOneMinus A := by
  have a0 : A 0 0 = 0 := by linarith [hA 0 0]
  have a1 : A 1 1 = 0 := by linarith [hA 1 1]
  have a2 : A 2 2 = 0 := by linarith [hA 2 2]
  have a3 : A 3 3 = 0 := by linarith [hA 3 3]
  have b0 : B 0 0 = 0 := by linarith [hB 0 0]
  have b1 : B 1 1 = 0 := by linarith [hB 1 1]
  have b2 : B 2 2 = 0 := by linarith [hB 2 2]
  have b3 : B 3 3 = 0 := by linarith [hB 3 3]
  ext <;> simp [soFourToSpOneMinus, Fin.sum_univ_four, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, hA 0 1, hB 0 1, hA 0 2, hB 0 2, hA 0 3, hB 0 3, hA 1 2, hB 1 2, hA 1 3, hB 1 3, hA 2 3, hB 2 3, a0, a1, a2, a3, b0, b1, b2, b3] <;> ring

end SelfDualFormCurvature
end MonopoleEquations
