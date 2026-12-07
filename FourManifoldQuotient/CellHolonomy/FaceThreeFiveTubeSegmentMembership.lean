import FourManifoldQuotient.CellHolonomy.FaceThreeFiveTubePaths
import FourManifoldQuotient.CellHolonomy.WordNormalForm

open Set unitInterval Complex

namespace FourManifoldQuotient

namespace FaceThreeFiveTube

theorem pos_or_ne_zero_of_eq_zero_imp_pos {x y : ℝ} (h : y = 0 → 0 < x) : 0 < x ∨ y ≠ 0 := by
  by_cases hy : y = 0
  · exact Or.inl (h hy)
  · exact Or.inr hy

theorem isAdmissibleBase_segment_of_le_of_le (a₁ b₁ a₂ b₂ : ℝ)
    (hab : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → b₁ + t * (b₂ - b₁) = 0 →
      a₁ + t * (a₂ - a₁) ≠ 1 ∧ a₁ + t * (a₂ - a₁) ≠ -1)
    (ha1 : -3 ≤ a₁ ∧ a₁ ≤ 3) (ha2 : -3 ≤ a₂ ∧ a₂ ≤ 3) (hb1 : -1 ≤ b₁ ∧ b₁ ≤ 1)
    (hb2 : -1 ≤ b₂ ∧ b₂ ≤ 1) :
    ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsAdmissibleBase (ofReIm (a₁ + t * (a₂ - a₁)) (b₁ + t * (b₂ - b₁))) :=
  isAdmissibleBase_segment_of_abs_le a₁ b₁ a₂ b₂ hab (abs_le.mpr ha1) (abs_le.mpr ha2) (abs_le.mpr hb1) (abs_le.mpr hb2)

theorem isAdmissibleBase_ofReIm_zero_three_tenths : IsAdmissibleBase (ofReIm 0 (3 / 10)) :=
  isAdmissibleBase_ofReIm _ _ (Or.inl (by norm_num)) (by norm_num) (abs_le.mpr ⟨by norm_num, by norm_num⟩)

noncomputable def basePoint : ↥(pantsTube verticalTubeRadius) := tubePoint (ofReIm 0 (3 / 10)) (Real.pi / 2) isAdmissibleBase_ofReIm_zero_three_tenths

noncomputable def segmentBaseToNegThree := segmentPath 0 (3 / 10) (-3) 0 (isAdmissibleBase_segment_of_le_of_le _ _ _ _
  (by intro t _ _ _; constructor <;> intro _ <;> linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem tubeToComplement_segmentBaseToNegThree_mem (s : I) : tubeToComplement (segmentBaseToNegThree s) ∈ chamberSlitSet 3 := by
  unfold segmentBaseToNegThree; rw [segmentPath_apply]; apply tubeToComplement_mem_chamberSlitSet; intro i
  have := s.2.1; have := s.2.2
  fin_cases i <;> apply pos_or_ne_zero_of_eq_zero_imp_pos <;> intro hy <;> simp [formRe, formIm, chamberSignVector] at hy ⊢ <;> first | linarith | (subst hy; norm_num)

noncomputable def segmentNegThreeToBelow := segmentPath (-3) 0 (-3) (-3 / 10) (isAdmissibleBase_segment_of_le_of_le _ _ _ _
  (by intro t _ _ _; constructor <;> intro _ <;> linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem tubeToComplement_segmentNegThreeToBelow_mem (s : I) : tubeToComplement (segmentNegThreeToBelow s) ∈ chamberSlitSet 3 := by
  unfold segmentNegThreeToBelow; rw [segmentPath_apply]; apply tubeToComplement_mem_chamberSlitSet; intro i
  have := s.2.1; have := s.2.2
  fin_cases i <;> apply pos_or_ne_zero_of_eq_zero_imp_pos <;> intro hy <;> simp [formRe, formIm, chamberSignVector] at hy ⊢ <;> first | linarith | (subst hy; norm_num)

noncomputable def segmentNegThreeBelowToOrigin := segmentPath (-3) (-3 / 10) 0 0 (isAdmissibleBase_segment_of_le_of_le _ _ _ _
  (by intro t _ _ _; constructor <;> intro _ <;> linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem tubeToComplement_segmentNegThreeBelowToOrigin_mem (s : I) : tubeToComplement (segmentNegThreeBelowToOrigin s) ∈ chamberSlitSet 1 := by
  unfold segmentNegThreeBelowToOrigin; rw [segmentPath_apply]; apply tubeToComplement_mem_chamberSlitSet; intro i
  have := s.2.1; have := s.2.2
  fin_cases i <;> apply pos_or_ne_zero_of_eq_zero_imp_pos <;> intro hy <;> simp [formRe, formIm, chamberSignVector] at hy ⊢ <;> first | linarith | (subst hy; norm_num)

noncomputable def segmentOriginToBase := segmentPath 0 0 0 (3 / 10) (isAdmissibleBase_segment_of_le_of_le _ _ _ _
  (by intro t _ _ _; constructor <;> intro _ <;> linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem tubeToComplement_segmentOriginToBase_mem (s : I) : tubeToComplement (segmentOriginToBase s) ∈ chamberSlitSet 1 := by
  unfold segmentOriginToBase; rw [segmentPath_apply]; apply tubeToComplement_mem_chamberSlitSet; intro i
  have := s.2.1; have := s.2.2
  fin_cases i <;> apply pos_or_ne_zero_of_eq_zero_imp_pos <;> intro hy <;> simp [formRe, formIm, chamberSignVector] at hy ⊢ <;> first | linarith | (subst hy; norm_num)

noncomputable def segmentBaseToOrigin := segmentPath 0 (3 / 10) 0 0 (isAdmissibleBase_segment_of_le_of_le _ _ _ _
  (by intro t _ _ _; constructor <;> intro _ <;> linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem tubeToComplement_segmentBaseToOrigin_mem (s : I) : tubeToComplement (segmentBaseToOrigin s) ∈ chamberSlitSet 1 := by
  unfold segmentBaseToOrigin; rw [segmentPath_apply]; apply tubeToComplement_mem_chamberSlitSet; intro i
  have := s.2.1; have := s.2.2
  fin_cases i <;> apply pos_or_ne_zero_of_eq_zero_imp_pos <;> intro hy <;> simp [formRe, formIm, chamberSignVector] at hy ⊢ <;> first | linarith | (subst hy; norm_num)

noncomputable def segmentOriginToThreeBelow := segmentPath 0 0 3 (-3 / 10) (isAdmissibleBase_segment_of_le_of_le _ _ _ _
  (by intro t _ _ _; constructor <;> intro _ <;> linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem tubeToComplement_segmentOriginToThreeBelow_mem (s : I) : tubeToComplement (segmentOriginToThreeBelow s) ∈ chamberSlitSet 1 := by
  unfold segmentOriginToThreeBelow; rw [segmentPath_apply]; apply tubeToComplement_mem_chamberSlitSet; intro i
  have := s.2.1; have := s.2.2
  fin_cases i <;> apply pos_or_ne_zero_of_eq_zero_imp_pos <;> intro hy <;> simp [formRe, formIm, chamberSignVector] at hy ⊢ <;> first | linarith | (subst hy; norm_num)

noncomputable def segmentThreeBelowToThree := segmentPath 3 (-3 / 10) 3 0 (isAdmissibleBase_segment_of_le_of_le _ _ _ _
  (by intro t _ _ _; constructor <;> intro _ <;> linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem tubeToComplement_segmentThreeBelowToThree_mem (s : I) : tubeToComplement (segmentThreeBelowToThree s) ∈ chamberSlitSet 0 := by
  unfold segmentThreeBelowToThree; rw [segmentPath_apply]; apply tubeToComplement_mem_chamberSlitSet; intro i
  have := s.2.1; have := s.2.2
  fin_cases i <;> apply pos_or_ne_zero_of_eq_zero_imp_pos <;> intro hy <;> simp [formRe, formIm, chamberSignVector] at hy ⊢ <;> first | linarith | (subst hy; norm_num)

noncomputable def segmentThreeToBase := segmentPath 3 0 0 (3 / 10) (isAdmissibleBase_segment_of_le_of_le _ _ _ _
  (by intro t _ _ _; constructor <;> intro _ <;> linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem tubeToComplement_segmentThreeToBase_mem (s : I) : tubeToComplement (segmentThreeToBase s) ∈ chamberSlitSet 0 := by
  unfold segmentThreeToBase; rw [segmentPath_apply]; apply tubeToComplement_mem_chamberSlitSet; intro i
  have := s.2.1; have := s.2.2
  fin_cases i <;> apply pos_or_ne_zero_of_eq_zero_imp_pos <;> intro hy <;> simp [formRe, formIm, chamberSignVector] at hy ⊢ <;> first | linarith | (subst hy; norm_num)

theorem tubeToComplement_base_mem_imaginaryDirectionTube (hw : IsAdmissibleBase (ofReIm 0 (3 / 10))) : tubeToComplement (tubePoint (ofReIm 0 (3 / 10)) (Real.pi / 2) hw) ∈ imaginaryDirectionTube 1 := by
  apply tubeToComplement_mem_imaginaryDirectionTube; intro i; fin_cases i <;> simp [formIm, imaginaryDirectionSign] <;> norm_num

theorem tubeToComplement_negThreeBelow_mem_imaginaryDirectionTube (hw : IsAdmissibleBase (ofReIm (-3) (-3 / 10))) : tubeToComplement (tubePoint (ofReIm (-3) (-3 / 10)) (Real.pi / 2) hw) ∈ imaginaryDirectionTube 0 := by
  apply tubeToComplement_mem_imaginaryDirectionTube; intro i; fin_cases i <;> simp [formIm, imaginaryDirectionSign] <;> norm_num

theorem tubeToComplement_threeBelow_mem_imaginaryDirectionTube (hw : IsAdmissibleBase (ofReIm 3 (-3 / 10))) : tubeToComplement (tubePoint (ofReIm 3 (-3 / 10)) (Real.pi / 2) hw) ∈ imaginaryDirectionTube 0 := by
  apply tubeToComplement_mem_imaginaryDirectionTube; intro i; fin_cases i <;> simp [formIm, imaginaryDirectionSign] <;> norm_num

theorem tubeToComplement_base_threeHalfPi_mem_imaginaryDirectionTube : tubeToComplement (tubePoint (ofReIm 0 (3 / 10)) (Real.pi / 2 + Real.pi) isAdmissibleBase_ofReIm_zero_three_tenths) ∈ imaginaryDirectionTube 3 := by
  apply tubeToComplement_mem_imaginaryDirectionTube; intro i; fin_cases i <;> simp [formIm, imaginaryDirectionSign, Real.sin_add_pi] <;> norm_num

theorem tubeToComplement_base_mem_chamberSlitSet_of_cos_nonpos (θ : ℝ) (hc : Real.cos θ ≤ 0) : tubeToComplement (tubePoint (ofReIm 0 (3 / 10)) θ isAdmissibleBase_ofReIm_zero_three_tenths) ∈ chamberSlitSet 9 := by
  apply tubeToComplement_mem_chamberSlitSet; intro i
  have hsc := Real.sin_sq_add_cos_sq θ
  fin_cases i <;> apply pos_or_ne_zero_of_eq_zero_imp_pos <;> intro hy <;> simp [formRe, formIm, chamberSignVector] at hy ⊢ <;> nlinarith

theorem tubeToComplement_base_mem_chamberSlitSet_of_cos_nonneg (θ : ℝ) (hc : 0 ≤ Real.cos θ) : tubeToComplement (tubePoint (ofReIm 0 (3 / 10)) θ isAdmissibleBase_ofReIm_zero_three_tenths) ∈ chamberSlitSet 0 := by
  apply tubeToComplement_mem_chamberSlitSet; intro i
  have hsc := Real.sin_sq_add_cos_sq θ
  fin_cases i <;> apply pos_or_ne_zero_of_eq_zero_imp_pos <;> intro hy <;> simp [formRe, formIm, chamberSignVector] at hy ⊢ <;> nlinarith

theorem circleExp_halfPi_add_two_pi : Circle.exp (Real.pi / 2 + 2 * Real.pi) = Circle.exp (Real.pi / 2) := by
  rw [Circle.exp_add]
  have : Circle.exp (2 * Real.pi) = 1 := by
    apply Circle.ext; rw [Circle.coe_exp]; push_cast; exact Complex.exp_two_pi_mul_I
  rw [this, mul_one]

noncomputable def angleArcHalfPiToThreeHalfPi := angleArcPath (ofReIm 0 (3 / 10)) isAdmissibleBase_ofReIm_zero_three_tenths (Real.pi / 2) (Real.pi / 2 + Real.pi)
  (Real.pi / 2 + Real.pi) rfl

noncomputable def angleArcThreeHalfPiToFiveHalfPi := angleArcPath (ofReIm 0 (3 / 10)) isAdmissibleBase_ofReIm_zero_three_tenths (Real.pi / 2 + Real.pi) (Real.pi / 2 + 2 * Real.pi)
  (Real.pi / 2) circleExp_halfPi_add_two_pi

theorem tubeToComplement_angleArcHalfPiToThreeHalfPi_mem (s : I) : tubeToComplement (angleArcHalfPiToThreeHalfPi s) ∈ chamberSlitSet 9 := by
  unfold angleArcHalfPiToThreeHalfPi; rw [angleArcPath_apply]; apply tubeToComplement_base_mem_chamberSlitSet_of_cos_nonpos
  have h1 := s.2.1; have h2 := s.2.2; have hp := Real.pi_pos
  apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> nlinarith

theorem tubeToComplement_angleArcThreeHalfPiToFiveHalfPi_mem (s : I) : tubeToComplement (angleArcThreeHalfPiToFiveHalfPi s) ∈ chamberSlitSet 0 := by
  unfold angleArcThreeHalfPiToFiveHalfPi; rw [angleArcPath_apply]; apply tubeToComplement_base_mem_chamberSlitSet_of_cos_nonneg
  have h1 := s.2.1; have h2 := s.2.2; have hp := Real.pi_pos
  rw [← Real.cos_sub_two_pi]
  apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> nlinarith

end FaceThreeFiveTube

end FourManifoldQuotient
