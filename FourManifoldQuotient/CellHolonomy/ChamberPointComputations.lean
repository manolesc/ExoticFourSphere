import FourManifoldQuotient.CellHolonomy.ChamberPointPaths

open Set unitInterval Real

namespace FourManifoldQuotient
open GenericLocusHolonomy
namespace GenericLocusWinding

noncomputable def pointITwoI : ℂ × ℂ := (Complex.I, 2 * Complex.I)
noncomputable def pointIZero : ℂ × ℂ := (Complex.I, 0)
noncomputable def pointNegITwoI : ℂ × ℂ := (-Complex.I, 2 * Complex.I)
noncomputable def pointNegIZero : ℂ × ℂ := (-Complex.I, 0)
noncomputable def pointNegINegTwoI : ℂ × ℂ := (-Complex.I, -2 * Complex.I)
noncomputable def pointIMulNegTwoI : ℂ × ℂ := (Complex.I, -2 * Complex.I)
noncomputable def pointHalfTwo : ℂ × ℂ := ((1 / 2 : ℝ), (2 : ℝ))
noncomputable def pointThreeHalvesZero : ℂ × ℂ := ((3 / 2 : ℝ), (0 : ℝ))
noncomputable def pointNegHalfTwo : ℂ × ℂ := ((-1 / 2 : ℝ), (2 : ℝ))
noncomputable def pointNegOneHalf : ℂ × ℂ := ((-1 : ℝ), (1 / 2 : ℝ))
noncomputable def pointNegHalfZero : ℂ × ℂ := ((-1 / 2 : ℝ), (0 : ℝ))
noncomputable def pointNegThreeHalvesZero : ℂ × ℂ := ((-3 / 2 : ℝ), (0 : ℝ))

theorem imaginaryDirectionSign_mul_im_pos_pointITwoI : ∀ i, 0 < (imaginaryDirectionSign 1 i : ℝ) * (arrangementForm i pointITwoI).im := by
  intro i; fin_cases i <;> simp [arrangementForm, imaginaryDirectionSign, pointITwoI] <;> norm_num
theorem imaginaryDirectionSign_mul_im_pos_pointIZero : ∀ i, 0 < (imaginaryDirectionSign 0 i : ℝ) * (arrangementForm i pointIZero).im := by
  intro i; fin_cases i <;> simp [arrangementForm, imaginaryDirectionSign, pointIZero] <;> norm_num
theorem imaginaryDirectionSign_mul_im_pos_pointNegITwoI : ∀ i, 0 < (imaginaryDirectionSign 2 i : ℝ) * (arrangementForm i pointNegITwoI).im := by
  intro i; fin_cases i <;> simp [arrangementForm, imaginaryDirectionSign, pointNegITwoI] <;> norm_num
theorem imaginaryDirectionSign_mul_im_pos_pointNegIZero : ∀ i, 0 < (imaginaryDirectionSign 3 i : ℝ) * (arrangementForm i pointNegIZero).im := by
  intro i; fin_cases i <;> simp [arrangementForm, imaginaryDirectionSign, pointNegIZero] <;> norm_num
theorem imaginaryDirectionSign_mul_im_pos_pointNegINegTwoI : ∀ i, 0 < (imaginaryDirectionSign 4 i : ℝ) * (arrangementForm i pointNegINegTwoI).im := by
  intro i; fin_cases i <;> simp [arrangementForm, imaginaryDirectionSign, pointNegINegTwoI] <;> norm_num
theorem imaginaryDirectionSign_mul_im_pos_pointIMulNegTwoI : ∀ i, 0 < (imaginaryDirectionSign 5 i : ℝ) * (arrangementForm i pointIMulNegTwoI).im := by
  intro i; fin_cases i <;> simp [arrangementForm, imaginaryDirectionSign, pointIMulNegTwoI] <;> norm_num

theorem arrangementFormsImNeZero_of_sign_mul_im_pos {D : Fin 6} {P : ℂ × ℂ} (h : ∀ i, 0 < (imaginaryDirectionSign D i : ℝ) * (arrangementForm i P).im) : ArrangementFormsImNeZero P :=
  fun i e => by have := h i; rw [e, mul_zero] at this; exact lt_irrefl _ this

theorem isRealChamberPoint_pointHalfTwo : IsRealChamberPoint 0 pointHalfTwo := by intro i; fin_cases i <;> simp [arrangementForm, chamberSignVector, pointHalfTwo] <;> norm_num
theorem isRealChamberPoint_pointThreeHalvesZero : IsRealChamberPoint 3 pointThreeHalvesZero := by intro i; fin_cases i <;> simp [arrangementForm, chamberSignVector, pointThreeHalvesZero] <;> norm_num
theorem isRealChamberPoint_pointNegHalfTwo : IsRealChamberPoint 6 pointNegHalfTwo := by intro i; fin_cases i <;> simp [arrangementForm, chamberSignVector, pointNegHalfTwo] <;> norm_num
theorem isRealChamberPoint_pointNegOneHalf : IsRealChamberPoint 7 pointNegOneHalf := by intro i; fin_cases i <;> simp [arrangementForm, chamberSignVector, pointNegOneHalf] <;> norm_num
theorem isRealChamberPoint_pointNegHalfZero : IsRealChamberPoint 8 pointNegHalfZero := by intro i; fin_cases i <;> simp [arrangementForm, chamberSignVector, pointNegHalfZero] <;> norm_num
theorem isRealChamberPoint_pointNegThreeHalvesZero : IsRealChamberPoint 9 pointNegThreeHalvesZero := by intro i; fin_cases i <;> simp [arrangementForm, chamberSignVector, pointNegThreeHalvesZero] <;> norm_num

theorem floor_arg_I_div_two_pi : ⌊Complex.arg Complex.I / (2 * π)⌋ = 0 := by
  rw [Complex.arg_I, Int.floor_eq_zero_iff]
  have : π / 2 / (2 * π) = 1 / 4 := by field_simp; ring
  rw [this]; constructor <;> norm_num

theorem floor_arg_neg_I_div_two_pi : ⌊Complex.arg (-Complex.I) / (2 * π)⌋ = -1 := by
  rw [Complex.arg_neg_I, Int.floor_eq_iff]
  have : -(π / 2) / (2 * π) = -1 / 4 := by field_simp; ring
  rw [this]; constructor <;> norm_num

theorem floor_pi_div_two_div_two_pi : ⌊π / 2 / (2 * π)⌋ = 0 := by
  have := floor_arg_I_div_two_pi; rwa [Complex.arg_I] at this

theorem floor_neg_pi_div_two_div_two_pi : ⌊-(π / 2) / (2 * π)⌋ = -1 := by
  have := floor_arg_neg_I_div_two_pi; rwa [Complex.arg_neg_I] at this

theorem chamberDirectionWord_apply_one_eq_nil : ∀ C : Fin 12, chamberDirectionWord C 1 = [] := by decide
theorem chamberDirectionWord_zero_apply_eq_nil : ∀ D : Fin 6, chamberDirectionWord 0 D = [] := by decide

end GenericLocusWinding
end FourManifoldQuotient
