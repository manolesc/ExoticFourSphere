import MonopoleEquations.RadialAndCylinderGauges.CentralElementReflectionLifts
open scoped Quaternion RealInnerProductSpace ContDiff
noncomputable section
namespace MonopoleEquations
namespace SymmetryGroupAction
open PlanarFieldEquations

open QuaternionStarNorm

theorem adjointAction_imaginaryUnitGauge_diagonalBasisSum : InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge diagonalBasisSum = -diagonalBasisSum := by
  ext α
  rcases α with ⟨a, k⟩ | b
  · rw [InfinitesimalGaugeAlgebra.adjointAction_inl]
    fin_cases a <;> fin_cases k <;>
      simp [imaginaryUnitGauge, diagonalBasisSum, InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply, Fin.sum_univ_three, conjImMatrix, imCoords, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · rw [InfinitesimalGaugeAlgebra.adjointAction_inr]; simp [imaginaryUnitGauge, diagonalBasisSum, InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply]

theorem adjointAction_imaginaryUnitGauge_torusVector (y : Fin 4 → ℝ) : InfinitesimalGaugeAlgebra.adjointAction imaginaryUnitGauge (torusVector y) = torusVector y := by
  ext α
  rcases α with ⟨a, k⟩ | b
  · rw [InfinitesimalGaugeAlgebra.adjointAction_inl]
    fin_cases a <;> fin_cases k <;>
      simp [imaginaryUnitGauge, torusVector, InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply, Fin.sum_univ_three, conjImMatrix, imCoords, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · rw [InfinitesimalGaugeAlgebra.adjointAction_inr]; simp [imaginaryUnitGauge]

theorem adjointAction_reflectionLift_torusVector (y : Fin 4 → ℝ) : InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2 (torusVector y) = torusVector ![-y 0, -y 1, y 2, y 3] := by
  ext α
  rcases α with ⟨a, k⟩ | b
  · rw [InfinitesimalGaugeAlgebra.adjointAction_inl]
    fin_cases a <;> fin_cases k <;>
      simp [reflectionLift, torusVector, InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply, Fin.sum_univ_three, conjImMatrix, imCoords, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · rw [InfinitesimalGaugeAlgebra.adjointAction_inr]
    fin_cases b <;> simp [reflectionLift, torusVector, InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply]

theorem adjointAction_reflectionLift_diagonalBasisSum : InfinitesimalGaugeAlgebra.adjointAction reflectionLift.2.2 diagonalBasisSum = diagonalBasisSum := by
  ext α
  rcases α with ⟨a, k⟩ | b
  · rw [InfinitesimalGaugeAlgebra.adjointAction_inl]
    fin_cases a <;> fin_cases k <;>
      simp [reflectionLift, diagonalBasisSum, InfinitesimalGaugeAlgebra.basisVector, EuclideanSpace.single_apply, Fin.sum_univ_three, conjImMatrix, imCoords, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  · rw [InfinitesimalGaugeAlgebra.adjointAction_inr]; simp [reflectionLift]

theorem rotationLift_mem_unitary (α : ℝ) {h : GaugeAmbientAlgebra 2 2} (hh : h ∈ unitary (GaugeAmbientAlgebra 2 2)) : rotationLift α h ∈ unitary (SpinGaugeMonoid 2 2) :=
  mem_unitary_spinGaugeMonoid_iff.2 ⟨mem_unitary_of_norm_eq_one (norm_quaternionExpJ _), mem_unitary_of_norm_eq_one (norm_quaternionExpJ _), hh⟩

theorem rotationLift_add_mul (α β : ℝ) (h h' : GaugeAmbientAlgebra 2 2) : rotationLift (α + β) (h * h') = rotationLift α h * rotationLift β h' := by
  simp only [rotationLift, Prod.mk_mul_mk, quaternionExpJ_mul]
  congr 2 <;> ring

theorem negationLift_eq_rotationLift : negationLift = rotationLift (-Real.pi) imaginaryUnitGauge := by
  simp only [negationLift, rotationLift]
  have e1 : quaternionExpJ (-(-Real.pi) / 2) = imaginaryUnits 1 := by
    ext <;> simp [quaternionExpJ, imaginaryUnits, neg_div, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have e2 : quaternionExpJ (-Real.pi / 2) = -imaginaryUnits 1 := by
    ext <;> simp [quaternionExpJ, imaginaryUnits, neg_div, Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [e1, e2]

end SymmetryGroupAction
end MonopoleEquations
