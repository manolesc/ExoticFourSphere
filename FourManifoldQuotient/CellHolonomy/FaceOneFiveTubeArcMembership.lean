import FourManifoldQuotient.CellHolonomy.FaceOneFiveTubePaths

open Set unitInterval

namespace FourManifoldQuotient

namespace FaceOneFiveTube

lemma continuousFaceMap_basePoint_mem : continuousFaceMap basePoint ∈ imaginaryDirectionTube 0 := by
  apply mem_imaginaryDirectionTube_of_sign_mul_im_pos; intro i
  show 0 < (imaginaryDirectionSign 0 i : ℝ) * (arrangementForm i (faceMap (tubePoint 0 0 (Real.pi / 2)))).im
  rw [arrangementForm_faceMap_tubePoint_im]; fin_cases i <;> simp [imaginaryDirectionSign] <;> norm_num

lemma continuousFaceMap_leftPoint_mem : continuousFaceMap leftPoint ∈ imaginaryDirectionTube 5 := by
  apply mem_imaginaryDirectionTube_of_sign_mul_im_pos; intro i
  show 0 < (imaginaryDirectionSign 5 i : ℝ) * (arrangementForm i (faceMap (tubePoint (-2) 0 (Real.pi / 2)))).im
  rw [arrangementForm_faceMap_tubePoint_im]; fin_cases i <;> simp [imaginaryDirectionSign] <;> norm_num

lemma continuousFaceMap_rightPoint_mem : continuousFaceMap rightPoint ∈ imaginaryDirectionTube 1 := by
  apply mem_imaginaryDirectionTube_of_sign_mul_im_pos; intro i
  show 0 < (imaginaryDirectionSign 1 i : ℝ) * (arrangementForm i (faceMap (tubePoint 2 0 (Real.pi / 2)))).im
  rw [arrangementForm_faceMap_tubePoint_im]; fin_cases i <;> simp [imaginaryDirectionSign] <;> norm_num

lemma continuousFaceMap_oppositeAnglePoint_mem : continuousFaceMap oppositeAnglePoint ∈ imaginaryDirectionTube 3 := by
  apply mem_imaginaryDirectionTube_of_sign_mul_im_pos; intro i
  show 0 < (imaginaryDirectionSign 3 i : ℝ) * (arrangementForm i (faceMap (tubePoint 0 0 (-(Real.pi / 2))))).im
  rw [arrangementForm_faceMap_tubePoint_im]; fin_cases i <;> simp [imaginaryDirectionSign] <;> norm_num

lemma continuousFaceMap_upperArcToLeft_mem (t : I) : continuousFaceMap (upperArcToLeft t) ∈ chamberSlitSet 2 := by
  have h0 := t.2.1; have h1 := t.2.2
  apply mem_chamberSlitSet_of_sign_pos_or_im_ne_zero; intro i
  show 0 < (chamberSignVector 2 i : ℝ) * (arrangementForm i (faceMap (tubePoint (-2 * t) (4 * t * (1 - t)) (Real.pi / 2)))).re ∨
    (arrangementForm i (faceMap (tubePoint (-2 * t) (4 * t * (1 - t)) (Real.pi / 2)))).im ≠ 0
  rw [arrangementForm_faceMap_tubePoint_re, arrangementForm_faceMap_tubePoint_im]; fin_cases i <;> simp [chamberSignVector]
  all_goals first
    | (left; nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), sq_nonneg (2 * (t : ℝ) - 1)])
    | (right; intro h; linarith)
    | (rcases eq_or_ne (t : ℝ) (1 / 2) with h | h
       · left; rw [h]; norm_num
       · right; intro h'; apply h; linarith)

lemma continuousFaceMap_lowerArcFromLeft_mem (t : I) : continuousFaceMap (lowerArcFromLeft t) ∈ chamberSlitSet 0 := by
  have h0 := t.2.1; have h1 := t.2.2
  apply mem_chamberSlitSet_of_sign_pos_or_im_ne_zero; intro i
  show 0 < (chamberSignVector 0 i : ℝ) * (arrangementForm i (faceMap (tubePoint (-2 + 2 * t) (-(4 * t * (1 - t))) (Real.pi / 2)))).re ∨
    (arrangementForm i (faceMap (tubePoint (-2 + 2 * t) (-(4 * t * (1 - t))) (Real.pi / 2)))).im ≠ 0
  rw [arrangementForm_faceMap_tubePoint_re, arrangementForm_faceMap_tubePoint_im]; fin_cases i <;> simp [chamberSignVector]
  all_goals first
    | (left; nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), sq_nonneg (2 * (t : ℝ) - 1)])
    | (right; intro h; linarith)
    | (rcases eq_or_ne (t : ℝ) (1 / 2) with h | h
       · left; rw [h]; norm_num
       · right; intro h'; apply h; linarith)

lemma continuousFaceMap_lowerArcToRight_mem (t : I) : continuousFaceMap (lowerArcToRight t) ∈ chamberSlitSet 0 := by
  have h0 := t.2.1; have h1 := t.2.2
  apply mem_chamberSlitSet_of_sign_pos_or_im_ne_zero; intro i
  show 0 < (chamberSignVector 0 i : ℝ) * (arrangementForm i (faceMap (tubePoint (2 * t) (-(4 * t * (1 - t))) (Real.pi / 2)))).re ∨
    (arrangementForm i (faceMap (tubePoint (2 * t) (-(4 * t * (1 - t))) (Real.pi / 2)))).im ≠ 0
  rw [arrangementForm_faceMap_tubePoint_re, arrangementForm_faceMap_tubePoint_im]; fin_cases i <;> simp [chamberSignVector]
  all_goals first
    | (left; nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), sq_nonneg (2 * (t : ℝ) - 1)])
    | (right; intro h; linarith)
    | (rcases eq_or_ne (t : ℝ) (1 / 2) with h | h
       · left; rw [h]; norm_num
       · right; intro h'; apply h; linarith)

lemma continuousFaceMap_upperArcFromRight_mem (t : I) : continuousFaceMap (upperArcFromRight t) ∈ chamberSlitSet 1 := by
  have h0 := t.2.1; have h1 := t.2.2
  apply mem_chamberSlitSet_of_sign_pos_or_im_ne_zero; intro i
  show 0 < (chamberSignVector 1 i : ℝ) * (arrangementForm i (faceMap (tubePoint (2 - 2 * t) (4 * t * (1 - t)) (Real.pi / 2)))).re ∨
    (arrangementForm i (faceMap (tubePoint (2 - 2 * t) (4 * t * (1 - t)) (Real.pi / 2)))).im ≠ 0
  rw [arrangementForm_faceMap_tubePoint_re, arrangementForm_faceMap_tubePoint_im]; fin_cases i <;> simp [chamberSignVector]
  all_goals first
    | (left; nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), sq_nonneg (2 * (t : ℝ) - 1)])
    | (right; intro h; linarith)
    | (rcases eq_or_ne (t : ℝ) (1 / 2) with h | h
       · left; rw [h]; norm_num
       · right; intro h'; apply h; linarith)

lemma continuousFaceMap_angleHalfTurn_mem (t : I) : continuousFaceMap (angleHalfTurn t) ∈ chamberSlitSet 7 := by
  have h0 := t.2.1; have h1 := t.2.2
  have hc : Real.cos (Real.pi / 2 + Real.pi * t) ≤ 0 := by
    apply Real.cos_nonpos_of_pi_div_two_le_of_le <;> nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le h0]
  have key : Real.cos (Real.pi / 2 + Real.pi * t) < 0 ∨ Real.sin (Real.pi / 2 + Real.pi * t) ≠ 0 := by
    rcases hc.lt_or_eq with h | h
    · left; exact h
    · right; intro hs; have := Real.sin_sq_add_cos_sq (Real.pi / 2 + Real.pi * t); rw [hs, h] at this; norm_num at this
  apply mem_chamberSlitSet_of_sign_pos_or_im_ne_zero; intro i
  show 0 < (chamberSignVector 7 i : ℝ) * (arrangementForm i (faceMap (tubePoint 0 0 (Real.pi / 2 + Real.pi * t)))).re ∨
    (arrangementForm i (faceMap (tubePoint 0 0 (Real.pi / 2 + Real.pi * t)))).im ≠ 0
  rw [arrangementForm_faceMap_tubePoint_re, arrangementForm_faceMap_tubePoint_im]; fin_cases i <;> simp [chamberSignVector]
  all_goals first
    | (left; linarith [Real.neg_one_le_cos (Real.pi / 2 + Real.pi * t), Real.cos_le_one (Real.pi / 2 + Real.pi * t)])
    | (rcases key with k | k
       · left; linarith
       · right; exact k)

lemma continuousFaceMap_angleHalfTurnBack_mem (t : I) : continuousFaceMap (angleHalfTurnBack t) ∈ chamberSlitSet 1 := by
  have h0 := t.2.1; have h1 := t.2.2
  have hc : 0 ≤ Real.cos (-(Real.pi / 2) + Real.pi * t) := by
    apply Real.cos_nonneg_of_mem_Icc; constructor <;> nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le h0]
  have key : 0 < Real.cos (-(Real.pi / 2) + Real.pi * t) ∨ Real.sin (-(Real.pi / 2) + Real.pi * t) ≠ 0 := by
    rcases hc.lt_or_eq with h | h
    · left; exact h
    · right; intro hs; have := Real.sin_sq_add_cos_sq (-(Real.pi / 2) + Real.pi * t); rw [hs, ← h] at this; norm_num at this
  apply mem_chamberSlitSet_of_sign_pos_or_im_ne_zero; intro i
  show 0 < (chamberSignVector 1 i : ℝ) * (arrangementForm i (faceMap (tubePoint 0 0 (-(Real.pi / 2) + Real.pi * t)))).re ∨
    (arrangementForm i (faceMap (tubePoint 0 0 (-(Real.pi / 2) + Real.pi * t)))).im ≠ 0
  rw [arrangementForm_faceMap_tubePoint_re, arrangementForm_faceMap_tubePoint_im]; fin_cases i <;> simp [chamberSignVector]
  all_goals first
    | (left; linarith [Real.neg_one_le_cos (-(Real.pi / 2) + Real.pi * t), Real.cos_le_one (-(Real.pi / 2) + Real.pi * t)])
    | (rcases key with k | k
       · left; linarith
       · right; exact k)

end FaceOneFiveTube

end FourManifoldQuotient
