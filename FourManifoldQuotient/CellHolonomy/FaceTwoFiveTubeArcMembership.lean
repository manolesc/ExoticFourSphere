import FourManifoldQuotient.CellHolonomy.FaceTwoFiveTubeFaceMap

open Set Complex Real

namespace FourManifoldQuotient
namespace FaceTwoFiveTube

theorem sin_three_mul_pi_div_two_eq_neg_one : Real.sin (3 * π / 2) = -1 := by
  rw [show 3 * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]

noncomputable def pointZeroAngleHalfPi : ↥(pantsTube verticalTubeRadius) :=
  ⟨tubePoint ((0 : ℝ) + (0 : ℝ) * I) (π / 2), tubePoint_mem_pantsTube _ _ _ (by norm_num) (by norm_num) (by norm_num)⟩

theorem faceMap_pointZeroAngleHalfPi_mem_imaginaryDirectionTube : continuousFaceMap pointZeroAngleHalfPi ∈ imaginaryDirectionTube 0 := by
  rw [pointZeroAngleHalfPi, continuousFaceMap_tubePoint_mem_imaginaryDirectionTube_iff]; intro i
  fin_cases i <;> simp [imaginaryDirectionSign, Circle.coe_exp, Complex.exp_re, Complex.exp_im, sin_three_mul_pi_div_two_eq_neg_one] <;> norm_num

noncomputable def pointNegTwoAngleHalfPi : ↥(pantsTube verticalTubeRadius) :=
  ⟨tubePoint ((-2 : ℝ) + (0 : ℝ) * I) (π / 2), tubePoint_mem_pantsTube _ _ _ (by norm_num) (by norm_num) (by norm_num)⟩

theorem faceMap_pointNegTwoAngleHalfPi_mem_imaginaryDirectionTube : continuousFaceMap pointNegTwoAngleHalfPi ∈ imaginaryDirectionTube 5 := by
  rw [pointNegTwoAngleHalfPi, continuousFaceMap_tubePoint_mem_imaginaryDirectionTube_iff]; intro i
  fin_cases i <;> simp [imaginaryDirectionSign, Circle.coe_exp, Complex.exp_re, Complex.exp_im, sin_three_mul_pi_div_two_eq_neg_one] <;> norm_num

noncomputable def pointTwoAngleHalfPi : ↥(pantsTube verticalTubeRadius) :=
  ⟨tubePoint ((2 : ℝ) + (0 : ℝ) * I) (π / 2), tubePoint_mem_pantsTube _ _ _ (by norm_num) (by norm_num) (by norm_num)⟩

theorem faceMap_pointTwoAngleHalfPi_mem_imaginaryDirectionTube : continuousFaceMap pointTwoAngleHalfPi ∈ imaginaryDirectionTube 1 := by
  rw [pointTwoAngleHalfPi, continuousFaceMap_tubePoint_mem_imaginaryDirectionTube_iff]; intro i
  fin_cases i <;> simp [imaginaryDirectionSign, Circle.coe_exp, Complex.exp_re, Complex.exp_im, sin_three_mul_pi_div_two_eq_neg_one] <;> norm_num

noncomputable def pointZeroAngleThreeHalfPi : ↥(pantsTube verticalTubeRadius) :=
  ⟨tubePoint ((0 : ℝ) + (0 : ℝ) * I) (3 * π / 2), tubePoint_mem_pantsTube _ _ _ (by norm_num) (by norm_num) (by norm_num)⟩

theorem faceMap_pointZeroAngleThreeHalfPi_mem_imaginaryDirectionTube : continuousFaceMap pointZeroAngleThreeHalfPi ∈ imaginaryDirectionTube 3 := by
  rw [pointZeroAngleThreeHalfPi, continuousFaceMap_tubePoint_mem_imaginaryDirectionTube_iff]; intro i
  fin_cases i <;> simp [imaginaryDirectionSign, Circle.coe_exp, Complex.exp_re, Complex.exp_im, sin_three_mul_pi_div_two_eq_neg_one] <;> norm_num

theorem tubePoint_upper_arc_to_neg_two_mem_pantsTube (t : unitInterval) : tubePoint ((-2 * (t : ℝ) : ℝ) + ((t : ℝ) * (1 - t) : ℝ) * I) (π / 2) ∈ pantsTube verticalTubeRadius := by
  obtain ⟨ht0, ht1⟩ := t.2
  have hq0 := mul_nonneg ht0 (sub_nonneg.2 ht1)
  refine tubePoint_mem_pantsTube _ _ _ ?_ ?_ ?_
  · rintro ⟨h1, h2⟩; nlinarith
  · rintro ⟨h1, h2⟩; nlinarith
  · have h4 : |(-2 * (t : ℝ) : ℝ)| ≤ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have h5 : |((t : ℝ) * (1 - t) : ℝ)| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    linarith

theorem faceMap_upper_arc_to_neg_two_mem_chamberSlitSet (t : unitInterval) : continuousFaceMap ⟨_, tubePoint_upper_arc_to_neg_two_mem_pantsTube t⟩ ∈ chamberSlitSet 5 := by
  obtain ⟨ht0, ht1⟩ := t.2
  have hq0 := mul_nonneg ht0 (sub_nonneg.2 ht1)
  rw [continuousFaceMap_tubePoint_mem_chamberSlitSet_iff]; intro i
  fin_cases i <;> simp [chamberSignVector, mem_slitPlane_iff, Circle.coe_exp, Complex.exp_re, Complex.exp_im, mul_add]
  all_goals first
    | (left; nlinarith)
    | (right; intro hc; nlinarith)
    | exact hq0.lt_or_eq.elim (fun hq => Or.inl (by nlinarith)) (fun hq => Or.inr (fun hc => by nlinarith))

theorem tubePoint_lower_arc_from_neg_two_mem_pantsTube (t : unitInterval) : tubePoint ((-2 + 2 * (t : ℝ) : ℝ) + (-((t : ℝ) * (1 - t)) : ℝ) * I) (π / 2) ∈ pantsTube verticalTubeRadius := by
  obtain ⟨ht0, ht1⟩ := t.2
  have hq0 := mul_nonneg ht0 (sub_nonneg.2 ht1)
  refine tubePoint_mem_pantsTube _ _ _ ?_ ?_ ?_
  · rintro ⟨h1, h2⟩; nlinarith
  · rintro ⟨h1, h2⟩; nlinarith
  · have h4 : |(-2 + 2 * (t : ℝ) : ℝ)| ≤ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have h5 : |(-((t : ℝ) * (1 - t)) : ℝ)| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    linarith

theorem continuousFaceMap_negTwoToZeroLower_mem_chamberSlitSet (t : unitInterval) : continuousFaceMap ⟨_, tubePoint_lower_arc_from_neg_two_mem_pantsTube t⟩ ∈ chamberSlitSet 2 := by
  obtain ⟨ht0, ht1⟩ := t.2
  have hq0 := mul_nonneg ht0 (sub_nonneg.2 ht1)
  rw [continuousFaceMap_tubePoint_mem_chamberSlitSet_iff]; intro i
  fin_cases i <;> simp [chamberSignVector, mem_slitPlane_iff, Circle.coe_exp, Complex.exp_re, Complex.exp_im, mul_add]
  all_goals first
    | (left; nlinarith)
    | (right; intro hc; nlinarith)
    | exact hq0.lt_or_eq.elim (fun hq => Or.inl (by nlinarith)) (fun hq => Or.inr (fun hc => by nlinarith))

theorem tubePoint_zeroToTwoLower_mem_pantsTube (t : unitInterval) : tubePoint ((2 * (t : ℝ) : ℝ) + (-((t : ℝ) * (1 - t)) : ℝ) * I) (π / 2) ∈ pantsTube verticalTubeRadius := by
  obtain ⟨ht0, ht1⟩ := t.2
  have hq0 := mul_nonneg ht0 (sub_nonneg.2 ht1)
  refine tubePoint_mem_pantsTube _ _ _ ?_ ?_ ?_
  · rintro ⟨h1, h2⟩; nlinarith
  · rintro ⟨h1, h2⟩; nlinarith
  · have h4 : |(2 * (t : ℝ) : ℝ)| ≤ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have h5 : |(-((t : ℝ) * (1 - t)) : ℝ)| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    linarith

theorem continuousFaceMap_zeroToTwoLower_mem_chamberSlitSet (t : unitInterval) : continuousFaceMap ⟨_, tubePoint_zeroToTwoLower_mem_pantsTube t⟩ ∈ chamberSlitSet 1 := by
  obtain ⟨ht0, ht1⟩ := t.2
  have hq0 := mul_nonneg ht0 (sub_nonneg.2 ht1)
  rw [continuousFaceMap_tubePoint_mem_chamberSlitSet_iff]; intro i
  fin_cases i <;> simp [chamberSignVector, mem_slitPlane_iff, Circle.coe_exp, Complex.exp_re, Complex.exp_im, mul_add]
  all_goals first
    | (left; nlinarith)
    | (right; intro hc; nlinarith)
    | exact hq0.lt_or_eq.elim (fun hq => Or.inl (by nlinarith)) (fun hq => Or.inr (fun hc => by nlinarith))

theorem tubePoint_twoToZeroUpper_mem_pantsTube (t : unitInterval) : tubePoint ((2 - 2 * (t : ℝ) : ℝ) + ((t : ℝ) * (1 - t) : ℝ) * I) (π / 2) ∈ pantsTube verticalTubeRadius := by
  obtain ⟨ht0, ht1⟩ := t.2
  have hq0 := mul_nonneg ht0 (sub_nonneg.2 ht1)
  refine tubePoint_mem_pantsTube _ _ _ ?_ ?_ ?_
  · rintro ⟨h1, h2⟩; nlinarith
  · rintro ⟨h1, h2⟩; nlinarith
  · have h4 : |(2 - 2 * (t : ℝ) : ℝ)| ≤ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    have h5 : |((t : ℝ) * (1 - t) : ℝ)| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    linarith

theorem continuousFaceMap_twoToZeroUpper_mem_chamberSlitSet (t : unitInterval) : continuousFaceMap ⟨_, tubePoint_twoToZeroUpper_mem_pantsTube t⟩ ∈ chamberSlitSet 3 := by
  obtain ⟨ht0, ht1⟩ := t.2
  have hq0 := mul_nonneg ht0 (sub_nonneg.2 ht1)
  rw [continuousFaceMap_tubePoint_mem_chamberSlitSet_iff]; intro i
  fin_cases i <;> simp [chamberSignVector, mem_slitPlane_iff, Circle.coe_exp, Complex.exp_re, Complex.exp_im, mul_add]
  all_goals first
    | (left; nlinarith)
    | (right; intro hc; nlinarith)
    | exact hq0.lt_or_eq.elim (fun hq => Or.inl (by nlinarith)) (fun hq => Or.inr (fun hc => by nlinarith))

theorem tubePoint_angleFromHalfPi_mem_pantsTube (t : unitInterval) : tubePoint ((0 : ℝ) + (0 : ℝ) * I) (π / 2 + π * (t : ℝ)) ∈ pantsTube verticalTubeRadius :=
  tubePoint_mem_pantsTube _ _ _ (by norm_num) (by norm_num) (by norm_num)

theorem continuousFaceMap_angleFromHalfPi_mem_chamberSlitSet (t : unitInterval) : continuousFaceMap ⟨_, tubePoint_angleFromHalfPi_mem_pantsTube t⟩ ∈ chamberSlitSet 10 := by
  obtain ⟨ht0, ht1⟩ := t.2
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity : 0 ≤ π * (t : ℝ))
    (by nlinarith [Real.pi_pos])
  have hsc := Real.sin_sq_add_cos_sq (π * (t : ℝ))
  rw [continuousFaceMap_tubePoint_mem_chamberSlitSet_iff]; intro i
  fin_cases i <;> simp [chamberSignVector, mem_slitPlane_iff, Circle.coe_exp, Complex.exp_re, Complex.exp_im, mul_add]
  all_goals first
    | (left; nlinarith [Real.sin_le_one (π * t), Real.neg_one_le_sin (π * t)])
    | exact hs.lt_or_eq.elim (fun hq => Or.inl (by nlinarith)) (fun hq => Or.inr (fun hc => by nlinarith))

theorem tubePoint_angleFromThreeHalfPi_mem_pantsTube (t : unitInterval) : tubePoint ((0 : ℝ) + (0 : ℝ) * I) (π / 2 + π * ((t : ℝ) + 1)) ∈ pantsTube verticalTubeRadius :=
  tubePoint_mem_pantsTube _ _ _ (by norm_num) (by norm_num) (by norm_num)

theorem continuousFaceMap_angleFromThreeHalfPi_mem_chamberSlitSet (t : unitInterval) : continuousFaceMap ⟨_, tubePoint_angleFromThreeHalfPi_mem_pantsTube t⟩ ∈ chamberSlitSet 4 := by
  obtain ⟨ht0, ht1⟩ := t.2
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity : 0 ≤ π * (t : ℝ))
    (by nlinarith [Real.pi_pos])
  have hsc := Real.sin_sq_add_cos_sq (π * (t : ℝ))
  rw [continuousFaceMap_tubePoint_mem_chamberSlitSet_iff]; intro i
  fin_cases i <;> simp [chamberSignVector, mem_slitPlane_iff, Circle.coe_exp, Complex.exp_re, Complex.exp_im, mul_add]
  all_goals first
    | (left; nlinarith [Real.sin_le_one (π * t), Real.neg_one_le_sin (π * t)])
    | exact hs.lt_or_eq.elim (fun hq => Or.inl (by nlinarith)) (fun hq => Or.inr (fun hc => by nlinarith))

end FaceTwoFiveTube
end FourManifoldQuotient
