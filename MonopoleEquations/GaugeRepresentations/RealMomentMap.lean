import MonopoleEquations.GaugeRepresentations.ComplexMomentMap
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace ComplexMomentMap

theorem quaternionMomentMatrix_zero_eq_realMomentVector (c : ℍ) (j : Fin 3) : quaternionMomentMatrix c 0 j = realMomentVector (quaternionComplexCoords c) j := by
  fin_cases j <;> simp [quaternionMomentMatrix, inner_quaternion_eq_coords, realMomentVector, quaternionComplexCoords, imaginaryUnits, Complex.sq_norm, Complex.normSq_apply] <;> ring

theorem doubletMomentSp_zero_eq (x : Fin 2 → ℍ) (j : Fin 3) : doubletMomentSp x 0 j = (realMomentVector (positiveChargePart x) j + realMomentVector (negativeChargePart x) j) / 2 := by
  fin_cases j <;> simp [doubletMomentSp, quaternionMomentMatrix, inner_quaternion_eq_coords, realMomentVector, positiveChargePart, negativeChargePart, quaternionComplexCoords, imaginaryUnits, Complex.sq_norm, Complex.normSq_apply] <;> ring

theorem doubletMomentCircle_zero_eq (x : Fin 2 → ℍ) : doubletMomentCircle x 0 = (∑ a, (‖negativeChargePart x a‖ ^ 2 - ‖positiveChargePart x a‖ ^ 2)) / 2 := by
  simp [doubletMomentCircle, inner_quaternion_eq_coords, positiveChargePart, negativeChargePart, quaternionComplexCoords, imaginaryUnits, Complex.sq_norm, Complex.normSq_apply, Fin.sum_univ_two]; ring

theorem normSqSum_eq_half_sum_norm_sq (x : Fin 2 → ℍ) : normSqSum x = (∑ a, (‖negativeChargePart x a‖ ^ 2 + ‖positiveChargePart x a‖ ^ 2)) / 2 := by
  simp [normSqSum, norm_sq_quaternion_eq_coords, positiveChargePart, negativeChargePart, quaternionComplexCoords, imaginaryUnits, Complex.sq_norm, Complex.normSq_apply, Fin.sum_univ_two]; ring

theorem bifundamentalMomentFirst_zero_eq (R : BifundamentalIndex → ℍ) (j : Fin 3) :
    bifundamentalMomentFirst R 0 j = (∑ k, (realMomentVector (fun a => bifundamentalPositiveCharge R a k) j + realMomentVector (fun a => bifundamentalNegativeCharge R a k) j)) / 2 := by
  rw [bifundamentalMomentFirst_eq_sum_doubletMomentSp, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => doubletMomentSp_zero_eq _ j

theorem bifundamentalMomentCircle_zero_eq (R : BifundamentalIndex → ℍ) : bifundamentalMomentCircle R 0 = (∑ k, ∑ a, (‖bifundamentalNegativeCharge R a k‖ ^ 2 - ‖bifundamentalPositiveCharge R a k‖ ^ 2)) / 2 := by
  rw [bifundamentalMomentCircle_eq_sum_doubletMomentCircle, Finset.sum_div]
  exact Finset.sum_congr rfl fun l _ => doubletMomentCircle_zero_eq _

theorem bifundamentalMomentSecond_zero_eq (R : BifundamentalIndex → ℍ) (m : Fin 3) : (bifundamentalMomentSecond R 0 m : ℂ) = Complex.I * ∑ a,
    (crossProduct (bifundamentalPositiveCharge R a) (star (bifundamentalPositiveCharge R a)) + crossProduct (bifundamentalNegativeCharge R a) (star (bifundamentalNegativeCharge R a))) m := by
  fin_cases m <;> apply Complex.ext <;>
    simp [bifundamentalMomentSecond, alternatingSymbolThree, inner_quaternion_eq_coords, cross_apply, bifundamentalPositiveCharge, bifundamentalNegativeCharge, positiveChargePart, negativeChargePart, quaternionComplexCoords, imaginaryUnits, Fin.sum_univ_three, Fin.sum_univ_two] <;> ring

end ComplexMomentMap
open ComplexMomentMap

theorem realMomentMapIdentities_holds : RealMomentMapIdentities := ⟨quaternionMomentMatrix_zero_eq_realMomentVector, doubletMomentSp_zero_eq, fun x => ⟨doubletMomentCircle_zero_eq x, normSqSum_eq_half_sum_norm_sq x⟩, bifundamentalMomentFirst_zero_eq, bifundamentalMomentCircle_zero_eq, bifundamentalMomentSecond_zero_eq⟩
instance instFactRealMomentMapIdentities : Fact RealMomentMapIdentities := ⟨realMomentMapIdentities_holds⟩
end MonopoleEquations
