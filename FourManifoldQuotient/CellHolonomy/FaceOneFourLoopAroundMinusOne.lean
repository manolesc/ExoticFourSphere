import FourManifoldQuotient.CellHolonomy.FaceOneFourSegmentHolonomy

open Set unitInterval

namespace FourManifoldQuotient
namespace FaceOneFourTube

noncomputable section

variable {G : Type} [Group G]

theorem hasTubeRadiusGtTenth_horizontal {y : ℝ} (hy : 1/10 < |y|) (x1 x2 : ℝ) : ∀ t : I, HasTubeRadiusGtTenth (interpolate x1 x2 t) (interpolate y y t) := by
  intro t; apply hasTubeRadiusGtTenth_of_abs_gt <;> right <;> simpa [interpolate] using hy

theorem hasTubeRadiusGtTenth_vertical {x : ℝ} (h1 : 1/10 < |x - 1|) (h2 : 1/10 < |x + 1|) (y1 y2 : ℝ) :
    ∀ t : I, HasTubeRadiusGtTenth (interpolate x x t) (interpolate y1 y2 t) := by
  intro t; apply hasTubeRadiusGtTenth_of_abs_gt
  · left; simpa [interpolate] using h1
  · left; simpa [interpolate] using h2

theorem tenth_lt_abs_three_tenths : (1:ℝ)/10 < |3/10| := by rw [abs_of_pos (by norm_num)]; norm_num
theorem tenth_lt_abs_neg_three_tenths : (1:ℝ)/10 < |-3/10| := by rw [abs_of_neg (by norm_num)]; norm_num
theorem tenth_lt_abs_neg_two_sub_one : (1:ℝ)/10 < |-2 - 1| := by norm_num
theorem tenth_lt_abs_neg_two_add_one : (1:ℝ)/10 < |-2 + 1| := by norm_num
theorem tenth_lt_abs_zero_sub_one : (1:ℝ)/10 < |0 - 1| := by norm_num
theorem tenth_lt_abs_zero_add_one : (1:ℝ)/10 < |0 + 1| := by norm_num
theorem tenth_lt_abs_two_sub_one : (1:ℝ)/10 < |2 - 1| := by norm_num
theorem tenth_lt_abs_two_add_one : (1:ℝ)/10 < |2 + 1| := by norm_num

abbrev basePoint : ↥(pantsTube horizontalTubeRadius) := tubePoint 0 (3/10) (Real.pi / 2) (hasTubeRadiusGtTenth_left_of_forall_interpolate (hasTubeRadiusGtTenth_horizontal tenth_lt_abs_three_tenths 0 0))

def topSegmentLeft := segmentPath 0 (3/10) (Real.pi / 2) (-2) (3/10) (Real.pi / 2) (hasTubeRadiusGtTenth_horizontal tenth_lt_abs_three_tenths _ _)
def leftSegmentUpper := segmentPath (-2) (3/10) (Real.pi / 2) (-2) 0 (Real.pi / 2) (hasTubeRadiusGtTenth_vertical tenth_lt_abs_neg_two_sub_one tenth_lt_abs_neg_two_add_one _ _)
def leftSegmentLower := segmentPath (-2) 0 (Real.pi / 2) (-2) (-3/10) (Real.pi / 2) (hasTubeRadiusGtTenth_vertical tenth_lt_abs_neg_two_sub_one tenth_lt_abs_neg_two_add_one _ _)
def bottomSegmentRight := segmentPath (-2) (-3/10) (Real.pi / 2) 0 (-3/10) (Real.pi / 2) (hasTubeRadiusGtTenth_horizontal tenth_lt_abs_neg_three_tenths _ _)
def centerSegmentLower := segmentPath 0 (-3/10) (Real.pi / 2) 0 0 (Real.pi / 2) (hasTubeRadiusGtTenth_vertical tenth_lt_abs_zero_sub_one tenth_lt_abs_zero_add_one _ _)
def centerSegmentUpper := segmentPath 0 0 (Real.pi / 2) 0 (3/10) (Real.pi / 2) (hasTubeRadiusGtTenth_vertical tenth_lt_abs_zero_sub_one tenth_lt_abs_zero_add_one _ _)

def loopAroundMinusOne := (topSegmentLeft.trans (leftSegmentUpper.trans leftSegmentLower)).trans (bottomSegmentRight.trans (centerSegmentLower.trans centerSegmentUpper))

theorem holonomy_loopAroundMinusOne_of_isPantsTable {K : Holonomy ↥(pantsTube horizontalTubeRadius) G} {α β μ : G} (hK : IsPantsTable K α β μ) : K.toFun loopAroundMinusOne = α := by
  simp only [loopAroundMinusOne, Holonomy.map_trans, topSegmentLeft, leftSegmentUpper, leftSegmentLower, bottomSegmentRight, centerSegmentLower, centerSegmentUpper]
  rw [holonomy_segmentPath_of_nonneg_im hK _ (by norm_num) (by norm_num), holonomy_segmentPath_of_nonneg_im hK _ (by norm_num) (by norm_num),
    holonomy_segmentPath_of_nonpos_im hK _ (by norm_num) (by norm_num), holonomy_segmentPath_of_nonpos_im hK _ (by norm_num) (by norm_num),
    holonomy_segmentPath_of_nonpos_im hK _ (by norm_num) (by norm_num), holonomy_segmentPath_of_nonneg_im hK _ (by norm_num) (by norm_num)]
  simp [lowerIntervalCorrection, complexOfReIm]
  norm_num

theorem holonomy_map_loopAroundMinusOne_of_isStandardGauge {H : Holonomy ↥arrangementComplement G} {v : FiveTuple G} (hv : IsStandardGauge H v) :
    H.toFun (loopAroundMinusOne.map continuousFaceMap.continuous) = v.evalWord [-5] * v.evalWord [-1, -4, -2, 4, 1] := by
  unfold loopAroundMinusOne topSegmentLeft leftSegmentUpper leftSegmentLower bottomSegmentRight centerSegmentLower centerSegmentUpper
  rw [Path.map_trans, H.map_trans]
  congr 1
  · rw [hv.toFun_eq_of_mem_chamberSlitSet 9 1 3 _ (continuousFaceMap_tubePoint_mem_imaginaryDirectionTube 1 _ _ _ _ (by intro i; fin_cases i <;> simp [imaginaryDirectionSign, formImParts] <;> norm_num))
      (continuousFaceMap_tubePoint_mem_imaginaryDirectionTube 3 _ _ _ _ (by intro i; fin_cases i <;> simp [imaginaryDirectionSign, formImParts] <;> norm_num))
      (map_trans_mem_of_forall_mem continuousFaceMap (segmentPath_map_mem_chamberSlitSet 9 _ ?_) (map_trans_mem_of_forall_mem continuousFaceMap (segmentPath_map_mem_chamberSlitSet 9 _ ?_) (segmentPath_map_mem_chamberSlitSet 9 _ ?_)))]
    · simp [chamberDirectionWord, mul_assoc]
    all_goals
      intro t i; have ht0 := t.2.1; have ht1 := t.2.2
      fin_cases i <;> simp [chamberSignVector, formRealParts, formImParts, interpolate] <;> first | (left; linarith) | (right; intro hh; linarith) | (left; norm_num; done) | (right; norm_num; done)
  · rw [hv.toFun_eq_of_mem_chamberSlitSet 2 3 1 _ (continuousFaceMap_tubePoint_mem_imaginaryDirectionTube 3 _ _ _ _ (by intro i; fin_cases i <;> simp [imaginaryDirectionSign, formImParts] <;> norm_num))
      (continuousFaceMap_tubePoint_mem_imaginaryDirectionTube 1 _ _ _ _ (by intro i; fin_cases i <;> simp [imaginaryDirectionSign, formImParts] <;> norm_num))
      (map_trans_mem_of_forall_mem continuousFaceMap (segmentPath_map_mem_chamberSlitSet 2 _ ?_) (map_trans_mem_of_forall_mem continuousFaceMap (segmentPath_map_mem_chamberSlitSet 2 _ ?_) (segmentPath_map_mem_chamberSlitSet 2 _ ?_)))]
    · simp [chamberDirectionWord, mul_assoc]
    all_goals
      intro t i; have ht0 := t.2.1; have ht1 := t.2.2
      fin_cases i <;> simp [chamberSignVector, formRealParts, formImParts, interpolate] <;> first | (left; linarith) | (right; intro hh; linarith) | (left; norm_num; done) | (right; norm_num; done)

end

end FaceOneFourTube
end FourManifoldQuotient
