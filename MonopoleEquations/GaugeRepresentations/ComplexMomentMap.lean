import MonopoleEquations.GaugeRepresentations.NormalFormsAndComplexMoments
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace ComplexMomentMap

theorem inner_quaternion_eq_coords (a b : ℍ) : ⟪a, b⟫ = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  simp [Quaternion.inner_def]

theorem norm_sq_quaternion_eq_coords (a : ℍ) : ‖a‖ ^ 2 = a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by
  rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, sq]

theorem complexMoment_sum (f : Fin 3 → Fin 3 → ℝ) : complexMoment (fun k => ∑ i, f i k) = ∑ i, complexMoment (f i) := by
  apply Complex.ext <;> simp [complexMoment, Complex.re_sum, Complex.im_sum]

theorem mk_inner_imaginaryUnits_mul_eq_complexSymplecticForm (c c' : ℍ) : (⟨⟪imaginaryUnits 1 * c, c'⟫, ⟪imaginaryUnits 2 * c, c'⟫⟩ : ℂ) = complexSymplecticForm (quaternionComplexCoords c) (quaternionComplexCoords c') := by
  apply Complex.ext <;> simp [inner_quaternion_eq_coords, complexSymplecticForm, quaternionComplexCoords, imaginaryUnits] <;> ring

theorem complexMoment_quaternionMomentMatrix (c : ℍ) (j : Fin 3) : complexMoment (fun k => quaternionMomentMatrix c k j) = complexSymmetricMoment (quaternionComplexCoords c) (quaternionComplexCoords c) j := by
  fin_cases j <;> apply Complex.ext <;> simp [complexMoment, quaternionMomentMatrix, inner_quaternion_eq_coords, complexSymmetricMoment, quaternionComplexCoords, imaginaryUnits] <;> ring

theorem complexMoment_doubletMomentSp (x : Fin 2 → ℍ) (j : Fin 3) : complexMoment (fun k => doubletMomentSp x k j) = complexSymmetricMoment (positiveChargePart x) (negativeChargePart x) j := by
  fin_cases j <;> apply Complex.ext <;> simp [complexMoment, doubletMomentSp, quaternionMomentMatrix, inner_quaternion_eq_coords, complexSymmetricMoment, positiveChargePart, negativeChargePart, quaternionComplexCoords, imaginaryUnits] <;> ring

theorem complexMoment_doubletMomentCircle (x : Fin 2 → ℍ) : complexMoment (doubletMomentCircle x) = Complex.I * complexSymplecticForm (positiveChargePart x) (negativeChargePart x) := by
  apply Complex.ext <;> simp [complexMoment, doubletMomentCircle, inner_quaternion_eq_coords, complexSymplecticForm, positiveChargePart, negativeChargePart, quaternionComplexCoords, imaginaryUnits] <;> ring

theorem bifundamentalMomentFirst_eq_sum_doubletMomentSp (R : BifundamentalIndex → ℍ) (k j : Fin 3) : bifundamentalMomentFirst R k j = ∑ l, doubletMomentSp (fun b => R (b, l)) k j := by
  simp only [bifundamentalMomentFirst, doubletMomentSp, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]

theorem bifundamentalMomentCircle_eq_sum_doubletMomentCircle (R : BifundamentalIndex → ℍ) (k : Fin 3) : bifundamentalMomentCircle R k = ∑ l, doubletMomentCircle (fun b => R (b, l)) k := by
  simp only [bifundamentalMomentCircle, doubletMomentCircle, Finset.mul_sum]

theorem complexMoment_bifundamentalMomentFirst (R : BifundamentalIndex → ℍ) (j : Fin 3) :
    complexMoment (fun k => bifundamentalMomentFirst R k j) = ∑ k, complexSymmetricMoment (fun a => bifundamentalPositiveCharge R a k) (fun a => bifundamentalNegativeCharge R a k) j := by
  simp only [bifundamentalMomentFirst_eq_sum_doubletMomentSp]
  rw [complexMoment_sum (fun l k => doubletMomentSp (fun b => R (b, l)) k j)]
  exact Finset.sum_congr rfl fun l _ => complexMoment_doubletMomentSp _ j

theorem complexMoment_bifundamentalMomentCircle (R : BifundamentalIndex → ℍ) : complexMoment (bifundamentalMomentCircle R) = Complex.I * (bifundamentalPositiveCharge R 0 ⬝ᵥ bifundamentalNegativeCharge R 1 - bifundamentalPositiveCharge R 1 ⬝ᵥ bifundamentalNegativeCharge R 0) := by
  rw [show bifundamentalMomentCircle R = fun k => ∑ l, doubletMomentCircle (fun b => R (b, l)) k from funext (bifundamentalMomentCircle_eq_sum_doubletMomentCircle R)]
  rw [complexMoment_sum (fun l k => doubletMomentCircle (fun b => R (b, l)) k)]
  simp only [complexMoment_doubletMomentCircle, dotProduct, complexSymplecticForm, bifundamentalPositiveCharge, bifundamentalNegativeCharge, ← Finset.sum_sub_distrib, Finset.mul_sum]

theorem complexMoment_bifundamentalMomentSecond (R : BifundamentalIndex → ℍ) (m : Fin 3) : complexMoment (fun k => bifundamentalMomentSecond R k m) =
    2 * (crossProduct (bifundamentalPositiveCharge R 0) (bifundamentalNegativeCharge R 1) - crossProduct (bifundamentalPositiveCharge R 1) (bifundamentalNegativeCharge R 0)) m := by
  fin_cases m <;> apply Complex.ext <;>
    simp [complexMoment, bifundamentalMomentSecond, alternatingSymbolThree, inner_quaternion_eq_coords, cross_apply, bifundamentalPositiveCharge, bifundamentalNegativeCharge, positiveChargePart, negativeChargePart, quaternionComplexCoords, imaginaryUnits, Fin.sum_univ_three, Fin.sum_univ_two] <;> ring

end ComplexMomentMap
open ComplexMomentMap

theorem complexMomentMapIdentities_holds : ComplexMomentMapIdentities := ⟨mk_inner_imaginaryUnits_mul_eq_complexSymplecticForm, complexMoment_quaternionMomentMatrix, complexMoment_doubletMomentSp, complexMoment_doubletMomentCircle, complexMoment_bifundamentalMomentFirst, complexMoment_bifundamentalMomentCircle, complexMoment_bifundamentalMomentSecond⟩
instance instFactComplexMomentMapIdentities : Fact ComplexMomentMapIdentities := ⟨complexMomentMapIdentities_holds⟩
end MonopoleEquations
