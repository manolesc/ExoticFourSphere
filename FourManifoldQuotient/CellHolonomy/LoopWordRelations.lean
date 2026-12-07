import FourManifoldQuotient.CellHolonomy.WordNormalForm

open FaceGroupPresentation

namespace FourManifoldQuotient
namespace PolarSegmentPaths

variable {G : Type} [Group G] {v : FiveTuple G}

theorem evalWord_mul_evalWord_eq_fourth : v.evalWord [4, -2, -5, -4] * v.evalWord [4, 5, 2] = v.fourth := by
  simp [FiveTuple.evalWord]; group

theorem twistOneFour_eq_evalWord : twistOneFour v.second v.fourth v.fifth = v.evalWord [4, 5, 2] := by
  simp [FiveTuple.evalWord, twistOneFour, mul_assoc]

set_option maxRecDepth 100000 in
theorem evalWord_eq_conj_twistTwoFour (h : v.SatisfiesPureMappingClassRelations) : v.evalWord [-1, -4, -2] = v.second * twistTwoFour v.first v.second v.third v.fourth * v.second⁻¹ := by
  rw [h.evalWord_eq_of_normalForm_eq (w' := [3, -1, -4, -3, -2]) (by decide +kernel)]
  simp [FiveTuple.evalWord, twistTwoFour, twistThreeFour]; group

set_option maxRecDepth 100000 in
theorem evalWord_mul_evalWord_eq_inv_fifth (h : v.SatisfiesPureMappingClassRelations) : v.evalWord [-1, -2, -5, -4, -3] * v.evalWord [2, 1, 3, 4] = v.fifth⁻¹ := by
  rw [← FiveTuple.evalWord_append, h.evalWord_eq_of_normalForm_eq (w' := [-5]) (by decide +kernel)]
  simp [FiveTuple.evalWord]

set_option maxRecDepth 100000 in
theorem inv_evalWord_mul_zpow_evalWord_eq_inv_third (h : v.SatisfiesPureMappingClassRelations) : (v.evalWord [2, 1, 3, 4])⁻¹ * v.evalWord [-1, -4, -2] ^ (-1 : ℤ) = v.third⁻¹ := by
  rw [zpow_neg_one, ← FiveTuple.evalWord_wordInv, ← FiveTuple.evalWord_wordInv, ← FiveTuple.evalWord_append,
    h.evalWord_eq_of_normalForm_eq (w' := [-3]) (by decide +kernel)]
  simp [FiveTuple.evalWord]

set_option maxRecDepth 100000 in
theorem inv_mul_inv_mul_zpow_evalWord_eq_fifth_mul_inv_sq (h : v.SatisfiesPureMappingClassRelations) : (v.evalWord [5, 2, -5])⁻¹ * (v.evalWord [4, -2, -5, -4])⁻¹ * v.evalWord [4, 5, 2] ^ (-2 : ℤ) =
    v.fifth * (twistOneFour v.second v.fourth v.fifth)⁻¹ * (twistOneFour v.second v.fourth v.fifth)⁻¹ := by
  have e : v.evalWord [4, 5, 2] ^ (-2 : ℤ) = (v.evalWord [4, 5, 2])⁻¹ * (v.evalWord [4, 5, 2])⁻¹ := by
    rw [zpow_neg, zpow_two, mul_inv_rev]
  rw [e, twistOneFour_eq_evalWord, ← FiveTuple.evalWord_wordInv, ← FiveTuple.evalWord_wordInv, ← FiveTuple.evalWord_wordInv, ← FiveTuple.evalWord_append, ← FiveTuple.evalWord_append,
    ← FiveTuple.evalWord_append, h.evalWord_eq_of_normalForm_eq (w' := [5] ++ wordInv [4, 5, 2] ++ wordInv [4, 5, 2]) (by decide +kernel)]
  simp only [FiveTuple.evalWord_append, FiveTuple.evalWord_wordInv]
  simp [FiveTuple.evalWord]

end PolarSegmentPaths
end FourManifoldQuotient
