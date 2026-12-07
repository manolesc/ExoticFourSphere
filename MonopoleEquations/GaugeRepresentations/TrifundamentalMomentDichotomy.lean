import MonopoleEquations.GaugeRepresentations.ConjugationLiftsAndKernels
import MonopoleEquations.GaugeRepresentations.MixedRotationCofactorIdentities
open scoped Quaternion RealInnerProductSpace
noncomputable section
namespace MonopoleEquations
namespace TrifundamentalMomentMatrices

theorem eq_zero_of_matrixEntriesSqSum_eq_zero {M : Fin 3 → Fin 3 → ℝ} (h : matrixEntriesSqSum M = 0) : M = 0 := by
  funext k j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => Finset.sum_nonneg (fun j _ => sq_nonneg (M k j)))).1 h k (Finset.mem_univ _)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (M k j))).1 h1 j
    (Finset.mem_univ _)
  exact pow_eq_zero_iff (two_ne_zero) |>.1 h2

theorem smul_entry_eq_zero_of_rows_orthonormal (M1 M₂ : Fin 3 → Fin 3 → ℝ) (c : ℝ)
    (h1 : ∀ i k, ∑ l, M1 i l * M1 k l = if i = k then c else 0)
    (h2 : ∀ l j, ∑ k, M1 k l * M₂ k j = 0) (i j : Fin 3) : c * M₂ i j = 0 := by
  calc c * M₂ i j = ∑ k, (if i = k then c else 0) * M₂ k j := by simp
    _ = ∑ k, (∑ l, M1 i l * M1 k l) * M₂ k j :=
        Finset.sum_congr rfl fun k _ => by rw [h1]
    _ = ∑ l, M1 i l * ∑ k, M1 k l * M₂ k j := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [h2]

end TrifundamentalMomentMatrices

open TrifundamentalMomentMatrices in
theorem trifundamentalMomentThirdZeroDichotomy_holds : TrifundamentalMomentThirdZeroDichotomy := by
  intro A h3
  rw [trifundamentalMomentThird_eq_mixedRotationMatrixDiff] at h3
  rw [trifundamentalMomentFirst_eq_rotationMatrixSum, trifundamentalMomentSecond_eq_mixedRotationMatrixSum]
  have h0 : matrixEntriesSqSum (0 : Fin 3 → Fin 3 → ℝ) = 0 := by simp [matrixEntriesSqSum]
  have hN : conjugateMixedRotationMatrix (quaternionTupleCoords A) = 0 := eq_zero_of_matrixEntriesSqSum_eq_zero (by rw [matrixEntriesSqSum_conjugateMixedRotationMatrix, h3, h0])
  have hT : ∀ i j, ∑ k, rotationMatrixSum (quaternionTupleCoords A) k i * mixedRotationMatrixSum (quaternionTupleCoords A) k j = 0 := by
    intro i j; rw [sum_rotationMatrixSum_mul_mixedRotationMatrixSum, hN]; fin_cases i <;> fin_cases j <;> simp [cofactorMatrix]
  have hS : ∀ i k, ∑ l, rotationMatrixSum (quaternionTupleCoords A) i l * rotationMatrixSum (quaternionTupleCoords A) k l =
      if i = k then matrixEntriesSqSum (rotationMatrixSum (quaternionTupleCoords A)) / 3 else 0 := by
    intro i k
    have := rowInner_sub_rowInner_eq_ite_sum_sq_div_three (quaternionTupleCoords A) i k
    rw [h3, h0] at this
    simpa only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero] using this
  have hc := smul_entry_eq_zero_of_rows_orthonormal _ _ _ hS hT
  by_cases h : matrixEntriesSqSum (rotationMatrixSum (quaternionTupleCoords A)) = 0
  · exact Or.inl (eq_zero_of_matrixEntriesSqSum_eq_zero h)
  · refine Or.inr (funext fun i => funext fun j => ?_)
    exact (mul_eq_zero.1 (hc i j)).resolve_left (div_ne_zero h three_ne_zero)

instance instFactTrifundamentalMomentThirdZeroDichotomy : Fact TrifundamentalMomentThirdZeroDichotomy := ⟨trifundamentalMomentThirdZeroDichotomy_holds⟩

end MonopoleEquations
