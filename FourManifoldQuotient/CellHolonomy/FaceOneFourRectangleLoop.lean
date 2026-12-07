import FourManifoldQuotient.CellHolonomy.FaceOneFourLoopAroundMinusOne

open Set unitInterval

namespace FourManifoldQuotient
namespace FaceOneFourTube

noncomputable section

variable {G : Type} [Group G]

def segmentLeftUpper := segmentPath 0 (3/10) (Real.pi / 2) 0 0 (Real.pi / 2) (hasTubeRadiusGtTenth_vertical tenth_lt_abs_zero_sub_one tenth_lt_abs_zero_add_one _ _)
def segmentLeftLower := segmentPath 0 0 (Real.pi / 2) 0 (-3/10) (Real.pi / 2) (hasTubeRadiusGtTenth_vertical tenth_lt_abs_zero_sub_one tenth_lt_abs_zero_add_one _ _)
def segmentBottom := segmentPath 0 (-3/10) (Real.pi / 2) 2 (-3/10) (Real.pi / 2) (hasTubeRadiusGtTenth_horizontal tenth_lt_abs_neg_three_tenths _ _)
def segmentRightLower := segmentPath 2 (-3/10) (Real.pi / 2) 2 0 (Real.pi / 2) (hasTubeRadiusGtTenth_vertical tenth_lt_abs_two_sub_one tenth_lt_abs_two_add_one _ _)
def segmentRightUpper := segmentPath 2 0 (Real.pi / 2) 2 (3/10) (Real.pi / 2) (hasTubeRadiusGtTenth_vertical tenth_lt_abs_two_sub_one tenth_lt_abs_two_add_one _ _)
def segmentTop := segmentPath 2 (3/10) (Real.pi / 2) 0 (3/10) (Real.pi / 2) (hasTubeRadiusGtTenth_horizontal tenth_lt_abs_three_tenths _ _)

def rectangleLoop := (segmentLeftUpper.trans segmentLeftLower).trans (segmentBottom.trans (segmentRightLower.trans (segmentRightUpper.trans segmentTop)))

theorem holonomy_rectangleLoop_of_isPantsTable {K : Holonomy ↥(pantsTube horizontalTubeRadius) G} {α β μ : G} (hK : IsPantsTable K α β μ) : K.toFun rectangleLoop = β := by
  simp only [rectangleLoop, Holonomy.map_trans, segmentLeftUpper, segmentLeftLower, segmentBottom, segmentRightLower, segmentRightUpper, segmentTop]
  rw [holonomy_segmentPath_of_nonneg_im hK _ (by norm_num) (by norm_num), holonomy_segmentPath_of_nonpos_im hK _ (by norm_num) (by norm_num),
    holonomy_segmentPath_of_nonpos_im hK _ (by norm_num) (by norm_num), holonomy_segmentPath_of_nonpos_im hK _ (by norm_num) (by norm_num),
    holonomy_segmentPath_of_nonneg_im hK _ (by norm_num) (by norm_num), holonomy_segmentPath_of_nonneg_im hK _ (by norm_num) (by norm_num)]
  simp [lowerIntervalCorrection, complexOfReIm]
  norm_num

theorem holonomy_map_rectangleLoop_of_isStandardGauge {H : Holonomy ↥arrangementComplement G} {v : FiveTuple G} (hv : IsStandardGauge H v) :
    H.toFun (rectangleLoop.map continuousFaceMap.continuous) = v.evalWord [-1, -4, 2, 4, 1] := by
  unfold rectangleLoop segmentLeftUpper segmentLeftLower segmentBottom segmentRightLower segmentRightUpper segmentTop
  rw [Path.map_trans, H.map_trans]
  rw [hv.toFun_eq_of_mem_chamberSlitSet 2 1 3 _ (continuousFaceMap_tubePoint_mem_imaginaryDirectionTube 1 _ _ _ _ (by intro i; fin_cases i <;> simp [imaginaryDirectionSign, formImParts] <;> norm_num))
      (continuousFaceMap_tubePoint_mem_imaginaryDirectionTube 3 _ _ _ _ (by intro i; fin_cases i <;> simp [imaginaryDirectionSign, formImParts] <;> norm_num))
      (map_trans_mem_of_forall_mem continuousFaceMap (segmentPath_map_mem_chamberSlitSet 2 _ ?_) (segmentPath_map_mem_chamberSlitSet 2 _ ?_)),
    hv.toFun_eq_of_mem_chamberSlitSet 0 3 1 _ (continuousFaceMap_tubePoint_mem_imaginaryDirectionTube 3 _ _ _ _ (by intro i; fin_cases i <;> simp [imaginaryDirectionSign, formImParts] <;> norm_num))
      (continuousFaceMap_tubePoint_mem_imaginaryDirectionTube 1 _ _ _ _ (by intro i; fin_cases i <;> simp [imaginaryDirectionSign, formImParts] <;> norm_num))
      (map_trans_mem_of_forall_mem continuousFaceMap (segmentPath_map_mem_chamberSlitSet 0 _ ?_) (map_trans_mem_of_forall_mem continuousFaceMap (segmentPath_map_mem_chamberSlitSet 0 _ ?_)
        (map_trans_mem_of_forall_mem continuousFaceMap (segmentPath_map_mem_chamberSlitSet 0 _ ?_) (segmentPath_map_mem_chamberSlitSet 0 _ ?_))))]
  · simp [chamberDirectionWord, mul_assoc]
  all_goals
    intro t i; have ht0 := t.2.1; have ht1 := t.2.2
    fin_cases i <;> simp [chamberSignVector, formRealParts, formImParts, interpolate] <;> first | (left; linarith) | (right; intro hh; linarith) | (left; norm_num; done) | (right; norm_num; done)

theorem cos_neg_or_sin_ne_zero_of_le_of_le (θ : ℝ) (h1 : Real.pi / 2 ≤ θ) (h2 : θ ≤ Real.pi / 2 + Real.pi) :
    Real.cos θ < 0 ∨ Real.sin θ ≠ 0 := by
  by_contra hc; push_neg at hc; obtain ⟨hc, hs⟩ := hc
  have h3 := Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith)
  have h4 := Real.sin_sq_add_cos_sq θ; rw [hs] at h4; nlinarith

theorem cos_pos_or_sin_ne_zero_of_le_of_le (θ : ℝ) (h1 : Real.pi / 2 + Real.pi ≤ θ) (h2 : θ ≤ Real.pi / 2 + 2 * Real.pi) :
    0 < Real.cos θ ∨ Real.sin θ ≠ 0 := by
  by_contra hc; push_neg at hc; obtain ⟨hc, hs⟩ := hc
  have h3 := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (x := θ - 2 * Real.pi) (by linarith) (by linarith)
  rw [Real.cos_sub_two_pi] at h3
  have h4 := Real.sin_sq_add_cos_sq θ; rw [hs] at h4; nlinarith

def halfTurnFromQuarter := segmentPath 0 (3/10) (Real.pi / 2) 0 (3/10) (Real.pi / 2 + Real.pi) (hasTubeRadiusGtTenth_horizontal tenth_lt_abs_three_tenths _ _)
def halfTurnFromThreeQuarter := segmentPath 0 (3/10) (Real.pi / 2 + Real.pi) 0 (3/10) (Real.pi / 2 + 2 * Real.pi) (hasTubeRadiusGtTenth_horizontal tenth_lt_abs_three_tenths _ _)

theorem floor_pi_div_two_div_two_pi : ⌊(Real.pi / 2) / (2 * Real.pi)⌋ = 0 := by
  have : (Real.pi / 2) / (2 * Real.pi) = 1/4 := by field_simp; ring
  rw [this]; norm_num [Int.floor_eq_iff]
theorem floor_three_pi_div_two_div_two_pi : ⌊(Real.pi / 2 + Real.pi) / (2 * Real.pi)⌋ = 0 := by
  have : (Real.pi / 2 + Real.pi) / (2 * Real.pi) = 3/4 := by field_simp; ring
  rw [this]; norm_num [Int.floor_eq_iff]
theorem floor_five_pi_div_two_div_two_pi : ⌊(Real.pi / 2 + 2 * Real.pi) / (2 * Real.pi)⌋ = 1 := by
  have : (Real.pi / 2 + 2 * Real.pi) / (2 * Real.pi) = 5/4 := by field_simp; ring
  rw [this]; norm_num [Int.floor_eq_iff]

theorem basePoint_eq_tubePoint : basePoint = tubePoint 0 (3/10) (Real.pi / 2 + 2 * Real.pi) (hasTubeRadiusGtTenth_right_of_forall_interpolate (hasTubeRadiusGtTenth_horizontal tenth_lt_abs_three_tenths 0 0)) := by
  have h2 : Circle.exp (2 * Real.pi) = 1 := by
    apply Circle.ext; rw [Circle.coe_exp]; push_cast; exact Complex.exp_two_pi_mul_I
  apply Subtype.ext
  simp [tubePoint, Circle.exp_add, h2]

theorem chamberSignVector_three_condition_of_le_of_le (x y θ : ℝ) (hx : x = 0) (hy : y = 3/10) (h1 : Real.pi / 2 ≤ θ)
    (h2 : θ ≤ Real.pi / 2 + Real.pi) :
    ∀ i, 0 < (chamberSignVector 3 i : ℝ) * formRealParts x y θ i ∨ (chamberSignVector 3 i : ℝ) * formImParts x y θ i ≠ 0 := by
  subst hx hy
  have htr := cos_neg_or_sin_ne_zero_of_le_of_le θ h1 h2
  have := Real.neg_one_le_sin θ; have := Real.cos_le_one θ
  intro i
  fin_cases i <;> simp [chamberSignVector, formRealParts, formImParts] <;> first | exact htr | (left; linarith) | (right; intro hh; linarith) | (left; norm_num; done) | (right; norm_num; done) | (exact htr.imp (fun h => by linarith) (fun h hh => h (by linarith)))

theorem formParts_chamberOne_of_angle_mem (x y θ : ℝ) (hx : x = 0) (hy : y = 3/10) (h1 : Real.pi / 2 + Real.pi ≤ θ)
    (h2 : θ ≤ Real.pi / 2 + 2 * Real.pi) :
    ∀ i, 0 < (chamberSignVector 1 i : ℝ) * formRealParts x y θ i ∨ (chamberSignVector 1 i : ℝ) * formImParts x y θ i ≠ 0 := by
  subst hx hy
  have htr := cos_pos_or_sin_ne_zero_of_le_of_le θ h1 h2
  have := Real.neg_one_le_sin θ; have := Real.cos_le_one θ
  intro i
  fin_cases i <;> simp [chamberSignVector, formRealParts, formImParts] <;> first | exact htr | (left; linarith) | (right; intro hh; linarith) | (left; norm_num; done) | (right; norm_num; done) | (exact htr.imp (fun h => by linarith) (fun h hh => h (by linarith)))

def angleLoop : Path basePoint basePoint := (halfTurnFromQuarter.trans halfTurnFromThreeQuarter).cast rfl basePoint_eq_tubePoint

theorem toFun_angleLoop_of_isPantsTable {K : Holonomy ↥(pantsTube horizontalTubeRadius) G} {α β μ : G} (hK : IsPantsTable K α β μ) : K.toFun angleLoop = μ := by
  rw [angleLoop, Holonomy.toFun_cast, Holonomy.map_trans, halfTurnFromQuarter, halfTurnFromThreeQuarter, holonomy_segmentPath_of_nonneg_im hK _ (by norm_num) (by norm_num),
    holonomy_segmentPath_of_nonneg_im hK _ (by norm_num) (by norm_num), floor_pi_div_two_div_two_pi, floor_three_pi_div_two_div_two_pi, floor_five_pi_div_two_div_two_pi]
  simp

theorem toFun_map_angleLoop_of_isStandardGauge {H : Holonomy ↥arrangementComplement G} {v : FiveTuple G} (hv : IsStandardGauge H v) :
    H.toFun (angleLoop.map continuousFaceMap.continuous) = v.evalWord [5, -1, 2, 4, 1] := by
  rw [H.toFun_eq_of_coe_eq (angleLoop.map continuousFaceMap.continuous) ((halfTurnFromQuarter.trans halfTurnFromThreeQuarter).map continuousFaceMap.continuous) rfl]
  unfold halfTurnFromQuarter halfTurnFromThreeQuarter
  rw [Path.map_trans, H.map_trans]
  rw [hv.toFun_eq_of_mem_chamberSlitSet 3 1 0 _ (continuousFaceMap_tubePoint_mem_imaginaryDirectionTube 1 _ _ _ _ (by intro i; fin_cases i <;> simp [imaginaryDirectionSign, formImParts] <;> norm_num))
      (continuousFaceMap_tubePoint_mem_imaginaryDirectionTube 0 _ _ _ _ (by intro i; fin_cases i <;> simp [imaginaryDirectionSign, formImParts] <;> norm_num))
      (segmentPath_map_mem_chamberSlitSet 3 _ ?_),
    hv.toFun_eq_of_mem_chamberSlitSet 1 0 1 _ (continuousFaceMap_tubePoint_mem_imaginaryDirectionTube 0 _ _ _ _ (by intro i; fin_cases i <;> simp [imaginaryDirectionSign, formImParts] <;> norm_num))
      (continuousFaceMap_tubePoint_mem_imaginaryDirectionTube 1 _ _ _ _ (by intro i; fin_cases i <;> simp [imaginaryDirectionSign, formImParts] <;> norm_num))
      (segmentPath_map_mem_chamberSlitSet 1 _ ?_)]
  · simp [chamberDirectionWord, mul_assoc]
  · intro t
    have ht0 := t.2.1; have ht1 := t.2.2
    refine formParts_chamberOne_of_angle_mem _ _ _ ?_ ?_ ?_ ?_ <;> simp only [interpolate] <;> nlinarith [Real.pi_pos]
  · intro t
    have ht0 := t.2.1; have ht1 := t.2.2
    refine chamberSignVector_three_condition_of_le_of_le _ _ _ ?_ ?_ ?_ ?_ <;> simp only [interpolate] <;> nlinarith [Real.pi_pos]

end

end FaceOneFourTube
end FourManifoldQuotient
