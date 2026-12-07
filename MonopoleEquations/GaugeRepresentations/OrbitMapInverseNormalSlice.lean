import MonopoleEquations.GaugeRepresentations.QuaternionicOrbitMapInverse
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace QuaternionicOrbitMapInverse
open FirstRepOrbitMapInjectivity

theorem quaternionMul_add_infinitesimalAction_eq_zero : bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) firstRepBasePointAtOne + bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit firstRepBasePointAtOne = 0 :=
  (QuaternionicRepresentationFacts.basePointStabilizerIsLine 1 (Or.inl rfl) (imaginaryUnits 0) diagonalImagUnit (star_imaginaryUnits 0)).2 ⟨1, by rw [one_smul], by rw [one_smul]; rfl⟩

theorem infinitesimalAction_diagonalImagUnit_eq_neg : bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit firstRepBasePointAtOne = -bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) firstRepBasePointAtOne := by
  rw [eq_neg_iff_add_eq_zero, add_comm]; exact quaternionMul_add_infinitesimalAction_eq_zero

theorem infinitesimalAction_bracket_diagonalImagUnit (ξ : InfinitesimalGaugeAlgebra 2 2) :
    bifundamentalDoubletFirstRep.infinitesimalAction (InfinitesimalGaugeAlgebra.bracket diagonalImagUnit ξ) firstRepBasePointAtOne = bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit (bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne) + bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) (bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne) := by
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.infinitesimalAction_bracket, ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply, infinitesimalAction_diagonalImagUnit_eq_neg, map_neg, QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply bifundamentalDoubletFirstRep_isQuaternionicUnitary]
  abel

theorem quaternionicOrbitMap_sum_smul (c : Fin 4 → Fin 4 → ℝ) (η : Fin 4 → InfinitesimalGaugeAlgebra 2 2) :
    bifundamentalDoubletFirstRep.quaternionicOrbitMap firstRepBasePointAtOne (fun k => ∑ l, c k l • η l) =
      ∑ l, bifundamentalDoubletFirstRep.quaternionMul (∑ k, c k l • quaternionBasis k) (bifundamentalDoubletFirstRep.infinitesimalAction (η l) firstRepBasePointAtOne) := by
  rw [quaternionicOrbitMap_eq_sum]
  simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply]
  exact Finset.sum_comm

theorem sum_quaternionMul_orbitMapInverse (φ : RepresentationSpace) : ∑ l, bifundamentalDoubletFirstRep.quaternionMul (quaternionBasis l) (bifundamentalDoubletFirstRep.infinitesimalAction (orbitMapInverse φ l) firstRepBasePointAtOne) = φ := by
  rw [← quaternionicOrbitMap_eq_sum, quaternionicOrbitMap_orbitMapInverse]

theorem orbitMapInverse_quaternionMul (p : ℍ) (φ : RepresentationSpace) (k : Fin 4) :
    orbitMapInverse (bifundamentalDoubletFirstRep.quaternionMul p φ) k = ∑ l, quaternionCoords (p * quaternionBasis l) k • orbitMapInverse φ l := by
  have h := orbitMapInverse_eq_of_quaternionicOrbitMap_eq (φ := bifundamentalDoubletFirstRep.quaternionMul p φ) (ξ := fun k => ∑ l, quaternionCoords (p * quaternionBasis l) k • orbitMapInverse φ l) (by
    rw [quaternionicOrbitMap_sum_smul]
    simp_rw [← eq_sum_quaternionCoords_smul_quaternionBasis]
    conv_rhs => rw [← sum_quaternionMul_orbitMapInverse φ, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul]; rfl)
  exact congrFun h k

theorem orbitMapInverse_sum_symbol (a : Fin 4 → InfinitesimalGaugeAlgebra 2 2) (k : Fin 4) :
    orbitMapInverse (∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) firstRepBasePointAtOne)) k = ∑ i, quaternionCoords (star (quaternionBasis i)) k • a i := by
  have h := orbitMapInverse_eq_of_quaternionicOrbitMap_eq (φ := ∑ i, bifundamentalDoubletFirstRep.symbol i (bifundamentalDoubletFirstRep.infinitesimalAction (a i) firstRepBasePointAtOne))
    (ξ := fun k => ∑ i, quaternionCoords (star (quaternionBasis i)) k • a i) (by
    rw [quaternionicOrbitMap_sum_smul]
    simp_rw [← eq_sum_quaternionCoords_smul_quaternionBasis]
    rfl)
  exact congrFun h k

theorem quaternionicOrbitMap_bracket_diagonalImagUnit (η : Fin 4 → InfinitesimalGaugeAlgebra 2 2) :
    bifundamentalDoubletFirstRep.quaternionicOrbitMap firstRepBasePointAtOne (fun k => InfinitesimalGaugeAlgebra.bracket diagonalImagUnit (η k)) =
      bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit (bifundamentalDoubletFirstRep.quaternionicOrbitMap firstRepBasePointAtOne η) + ∑ l, bifundamentalDoubletFirstRep.quaternionMul (quaternionBasis l * imaginaryUnits 0) (bifundamentalDoubletFirstRep.infinitesimalAction (η l) firstRepBasePointAtOne) := by
  rw [quaternionicOrbitMap_eq_sum, quaternionicOrbitMap_eq_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [infinitesimalAction_bracket_diagonalImagUnit, map_add, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul, ContinuousLinearMap.mul_apply, ← QuaternionicActionDerivative.infinitesimalAction_quaternionMul_apply bifundamentalDoubletFirstRep_isQuaternionicUnitary]

theorem orbitMapInverse_quaternionMul_add_infinitesimalAction (φ : RepresentationSpace) (k : Fin 4) :
    orbitMapInverse (bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) φ + bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit φ) k =
      InfinitesimalGaugeAlgebra.bracket diagonalImagUnit (orbitMapInverse φ k) + ∑ l, quaternionCoords (imaginaryUnits 0 * quaternionBasis l - quaternionBasis l * imaginaryUnits 0) k • orbitMapInverse φ l := by
  have h := orbitMapInverse_eq_of_quaternionicOrbitMap_eq (φ := bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) φ + bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit φ)
    (ξ := (fun k => InfinitesimalGaugeAlgebra.bracket diagonalImagUnit (orbitMapInverse φ k)) + fun k => ∑ l, quaternionCoords (imaginaryUnits 0 * quaternionBasis l - quaternionBasis l * imaginaryUnits 0) k • orbitMapInverse φ l) (by
    rw [map_add, quaternionicOrbitMap_bracket_diagonalImagUnit, quaternionicOrbitMap_sum_smul, quaternionicOrbitMap_orbitMapInverse, add_assoc, ← Finset.sum_add_distrib, add_comm]
    simp_rw [← eq_sum_quaternionCoords_smul_quaternionBasis]
    congr 1
    conv_rhs => rw [← sum_quaternionMul_orbitMapInverse φ, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_sub, ContinuousLinearMap.sub_apply, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul]
    simp only [ContinuousLinearMap.mul_apply]
    abel)
  exact congrFun h k

theorem inner_quaternionMul_quaternionicOrbitMap (p : ℍ) (ζ : InfinitesimalGaugeAlgebra 2 2) (η : Fin 4 → InfinitesimalGaugeAlgebra 2 2) :
    ⟪bifundamentalDoubletFirstRep.quaternionMul p (bifundamentalDoubletFirstRep.infinitesimalAction ζ firstRepBasePointAtOne), bifundamentalDoubletFirstRep.quaternionicOrbitMap firstRepBasePointAtOne η⟫ =
      ∑ m, ((star p * quaternionBasis m).re * orbitPairing ζ (η m) + (star p * quaternionBasis m).imI * orbitComplexStructureForm ζ (η m)) := by
  rw [quaternionicOrbitMap_eq_sum, inner_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_quaternionMul_left, ← ContinuousLinearMap.mul_apply, ← bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_mul, inner_infinitesimalAction_quaternionMul]

theorem inner_infinitesimalAction_quaternionicOrbitMap (ζ : InfinitesimalGaugeAlgebra 2 2) (η : Fin 4 → InfinitesimalGaugeAlgebra 2 2) :
    ⟪bifundamentalDoubletFirstRep.infinitesimalAction ζ firstRepBasePointAtOne, bifundamentalDoubletFirstRep.quaternionicOrbitMap firstRepBasePointAtOne η⟫ = orbitPairing ζ (η 0) + orbitComplexStructureForm ζ (η 1) := by
  have h := inner_quaternionMul_quaternionicOrbitMap 1 ζ η
  rw [bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one] at h
  rw [show ((1 : RepresentationSpace →L[ℝ] RepresentationSpace) (bifundamentalDoubletFirstRep.infinitesimalAction ζ firstRepBasePointAtOne)) = bifundamentalDoubletFirstRep.infinitesimalAction ζ firstRepBasePointAtOne from rfl] at h
  rw [h]
  simp [Fin.sum_univ_four, quaternionBasis, Quaternion.re_mul, Quaternion.imI_mul]

theorem inner_quaternionMul_imaginaryUnits_quaternionicOrbitMap (a : Fin 3) (ζ : InfinitesimalGaugeAlgebra 2 2) (η : Fin 4 → InfinitesimalGaugeAlgebra 2 2) :
    ⟪bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits a) (bifundamentalDoubletFirstRep.infinitesimalAction ζ firstRepBasePointAtOne), bifundamentalDoubletFirstRep.quaternionicOrbitMap firstRepBasePointAtOne η⟫ =
      ![orbitPairing ζ (η 1) - orbitComplexStructureForm ζ (η 0), orbitPairing ζ (η 2) - orbitComplexStructureForm ζ (η 3), orbitComplexStructureForm ζ (η 2) + orbitPairing ζ (η 3)] a := by
  rw [inner_quaternionMul_quaternionicOrbitMap]
  fin_cases a <;> simp [Fin.sum_univ_four, quaternionBasis, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul] <;> ring

theorem quaternionBasis_succ (a : Fin 3) : quaternionBasis a.succ = imaginaryUnits a := by
  fin_cases a <;> rfl

theorem sum_inner_polarizedMomentMap_eq_norm_sq_of_mem (φ : RepresentationSpace) (hφ : φ ∈ normalSlice) :
    ∑ a : Fin 3, ⟪bifundamentalDoubletFirstRep.polarizedMomentMap a firstRepBasePointAtOne φ, orbitMapInverse φ a.succ⟫ = ‖φ‖ ^ 2 := by
  simp only [QuaternionicRepresentation.inner_polarizedMomentMap]
  rw [← sum_inner]
  have e0 : bifundamentalDoubletFirstRep.infinitesimalAction (orbitMapInverse φ 0) firstRepBasePointAtOne + ∑ a : Fin 3, bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits a) (bifundamentalDoubletFirstRep.infinitesimalAction (orbitMapInverse φ a.succ) firstRepBasePointAtOne) = φ := by
    conv_rhs => rw [← sum_quaternionMul_orbitMapInverse φ, Fin.sum_univ_succ, quaternionBasis_zero, bifundamentalDoubletFirstRep_isQuaternionicUnitary.quaternionMul_one]
    simp only [quaternionBasis_succ]
    rfl
  have e := eq_sub_of_add_eq' e0
  rw [e, inner_sub_left, hφ (orbitMapInverse φ 0), sub_zero, real_inner_self_eq_norm_sq]

theorem quaternionMul_add_infinitesimalAction_mem_normalSlice (φ : RepresentationSpace) (hφ : φ ∈ normalSlice) : bifundamentalDoubletFirstRep.quaternionMul (imaginaryUnits 0) φ + bifundamentalDoubletFirstRep.infinitesimalAction diagonalImagUnit φ ∈ normalSlice := by
  intro ξ
  have h1 := bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_quaternionMul_imaginaryUnits_eq_neg 0 (bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne) φ
  have h2 := bifundamentalDoubletFirstRep_isQuaternionicUnitary.inner_infinitesimalAction_eq_neg diagonalImagUnit (bifundamentalDoubletFirstRep.infinitesimalAction ξ firstRepBasePointAtOne) φ
  have h3 := hφ (InfinitesimalGaugeAlgebra.bracket diagonalImagUnit ξ)
  rw [infinitesimalAction_bracket_diagonalImagUnit, inner_add_left] at h3
  rw [inner_add_right]; linarith

def sliceAdjointOperator : InfinitesimalGaugeAlgebra 2 2 →L[ℝ] InfinitesimalGaugeAlgebra 2 2 := (-(1 / 6 : ℝ)) • InfinitesimalGaugeAlgebra.bracket diagonalImagUnit

theorem sliceAdjointOperator_bracket_comm (ξ : InfinitesimalGaugeAlgebra 2 2) : sliceAdjointOperator (InfinitesimalGaugeAlgebra.bracket diagonalImagUnit ξ) = InfinitesimalGaugeAlgebra.bracket diagonalImagUnit (sliceAdjointOperator ξ) := by
  simp [sliceAdjointOperator, map_smul]

end QuaternionicOrbitMapInverse
end MonopoleEquations
