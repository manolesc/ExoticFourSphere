import MonopoleEquations.GaugeRepresentations.DefectZeroSetVanishingConditions
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace FirstRepDefectZeroSet

def imCoordsMatrix (R : BifundamentalIndex → ℍ) (a : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun j k => imCoords (R (a, k)) j

theorem isSymm_transpose_mul_of_bifundamentalCrossInner_eq_zero (R : BifundamentalIndex → ℍ) (hre : ∀ i, (R i).re = 0) (hg : bifundamentalCrossInner R = 0) :
    ((imCoordsMatrix R 0).transpose * imCoordsMatrix R 1).IsSymm := by
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  simp [bifundamentalCrossInner, alternatingSymbolThree, Fin.sum_univ_three, quaternion_inner_eq_coords, hre] at h0 h1 h2
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [imCoordsMatrix, Matrix.mul_apply, Fin.sum_univ_three, imCoords] <;> linarith

theorem isSymm_mul_transpose_of_bifundamentalRightMomentCircle_eq_zero (R : BifundamentalIndex → ℍ) (hre : ∀ i, (R i).re = 0) (hn : bifundamentalRightMomentCircle R = 0) :
    (imCoordsMatrix R 0 * (imCoordsMatrix R 1).transpose).IsSymm := by
  have h0 := congrFun hn 0
  have h1 := congrFun hn 1
  have h2 := congrFun hn 2
  simp [bifundamentalRightMomentCircle, Fin.sum_univ_three, quaternion_inner_eq_coords, hre, imaginaryUnits, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul] at h0 h1 h2
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [imCoordsMatrix, Matrix.mul_apply, Fin.sum_univ_three, imCoords] <;> linarith

theorem eq_sum_imCoords_smul_of_re_eq_zero (q : ℍ) (h : q.re = 0) : q = ∑ j, imCoords q j • imaginaryUnits j := by
  ext <;> simp [imCoords, imaginaryUnits, Fin.sum_univ_three, h]

theorem mul_sum_conjImMatrix_smul_mul_star (p g2 : ℍ) (M : Matrix (Fin 3) (Fin 3) ℝ) (Rc : Fin 3 → ℍ)
    (hR : ∀ l, Rc l = ∑ j, M j l • imaginaryUnits j) (k : Fin 3) :
    p * ∑ l, conjImMatrix g2 k l • (Rc l * star p) =
      ∑ m, (Matrix.of (conjImMatrix p) * M * (Matrix.of (conjImMatrix g2)).transpose) m k • imaginaryUnits m := by
  have e : ∀ l, p * (Rc l * star p) = ∑ m, (∑ j, conjImMatrix p m j * M j l) • imaginaryUnits m := by
    intro l
    rw [hR, ← mul_assoc, Finset.mul_sum, Finset.sum_mul]
    simp_rw [mul_smul_comm, smul_mul_assoc, mul_imaginaryUnits_mul_star]
    ext <;> simp [Fin.sum_univ_three, imaginaryUnits] <;> ring
  rw [Finset.mul_sum]
  simp_rw [mul_smul_comm, e]
  ext <;> simp [Fin.sum_univ_three, imaginaryUnits, Matrix.mul_apply] <;> ring

theorem sum_smul_imaginaryUnits_of_isDiag (D : Matrix (Fin 3) (Fin 3) ℝ) (hD : D.IsDiag) (k : Fin 3) :
    ∑ m, D m k • imaginaryUnits m = D k k • imaginaryUnits k :=
  Finset.sum_eq_single k (fun m _ hm => by rw [hD hm, zero_smul]) (by simp)

theorem firstRepNormalForm_inl (c : ℝ) (d : Fin 2 → Fin 3 → ℝ) (a : Fin 2) (k : Fin 3) :
    firstRepNormalForm c d (.inl (a, k)) = d a k • imaginaryUnits k := by simp [firstRepNormalForm]

theorem firstRepNormalForm_inr (c : ℝ) (d : Fin 2 → Fin 3 → ℝ) (b : Fin 2) :
    firstRepNormalForm c d (.inr b) = ![(c : ℍ), 0] b := by simp [firstRepNormalForm]

theorem firstRepNormalForm_rows_orthogonal_of_vanishingConditions (c : ℝ) (d : Fin 2 → Fin 3 → ℝ)
    (hv : VanishingConditions (fun i => firstRepNormalForm c d (.inl i)) (fun b => firstRepNormalForm c d (.inr b))) :
    ∑ k, d 0 k ^ 2 = c ^ 2 ∧ ∑ k, d 1 k ^ 2 = c ^ 2 ∧ ∑ k, d 0 k * d 1 k = 0 := by
  have hn := hv.normSqSum_eq_two_mul
  have hr := hv.bifundamentalRowNormSq_eq
  have hi := hv.bifundamentalRowInner_eq_zero
  simp only [normSqSum, bifundamentalRowNormSq, bifundamentalRowInner, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three, quaternion_norm_sq_eq_coords,
    quaternion_inner_eq_coords, firstRepNormalForm_inl, firstRepNormalForm_inr] at hn hr hi
  simp [imaginaryUnits] at hn hr hi
  simp only [Fin.sum_univ_three]
  refine ⟨by nlinarith, by nlinarith, by linarith⟩

theorem firstRep_groupAction_circle_one_inl (p g2 : ℍ) (w : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (a : Fin 2) (k : Fin 3) :
    bifundamentalDoubletFirstRep.groupAction ((![p, g2], 1) : GaugeAmbientAlgebra 2 2) w (.inl (a, k)) = ∑ l, conjImMatrix g2 k l • (w (.inl (a, l)) * star p) := by
  rw [firstRep_groupAction_inl]
  fin_cases a <;> simp [complexMulMatrix, Fin.sum_univ_two]

theorem firstRep_groupAction_circle_one_inr (p g2 : ℍ) (w : QuaternionInnerProductSpace (BifundamentalIndex ⊕ Fin 2)) (b : Fin 2) :
    bifundamentalDoubletFirstRep.groupAction ((![p, g2], 1) : GaugeAmbientAlgebra 2 2) w (.inr b) = w (.inr b) * star p := by
  rw [firstRep_groupAction_inr]
  fin_cases b <;> simp [complexMulMatrix, Fin.sum_univ_two]

end FirstRepDefectZeroSet
end MonopoleEquations
