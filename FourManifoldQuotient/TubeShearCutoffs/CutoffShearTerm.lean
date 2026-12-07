import FourManifoldQuotient.TubeShearCutoffs.CutoffShearAndTubeProperties

open scoped Manifold ContDiff Topology
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient
namespace TubeShear

variable (k : Parameters)

def cutoffShearTerm (z w : ℂ) : ℂ := (k.cutoffNearOne w : ℂ) * z * (1 + w)

lemma tubeShear_eq (z w : ℂ) : k.tubeShear z w = (4 * w + cutoffShearTerm k z w) / (4 - cutoffShearTerm k z w) := rfl

lemma cutoffNearOne_nonneg_and_le_one (hB : BasicCutoffProperties) (w : ℂ) : 0 ≤ k.cutoffNearOne w ∧ k.cutoffNearOne w ≤ 1 := hB.smoothCutoff_mem_unitInterval _

lemma norm_sub_one_lt_of_cutoffNearOne_ne_zero (hB : BasicCutoffProperties) (hc : 0 < k.cutoffRadius) {w : ℂ} (h : k.cutoffNearOne w ≠ 0) : ‖w - 1‖ < 3 / 2 * k.cutoffRadius := by
  by_contra h'
  exact h (hB.cutoffNearOne_eq_zero k w hc (not_lt.mp h'))

lemma norm_bounds_of_cutoffNearOne_ne_zero (hB : BasicCutoffProperties) (hc : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 100) {w : ℂ} (h : k.cutoffNearOne w ≠ 0) :
    ‖1 + w‖ ≤ 5 / 2 ∧ 9 / 10 ≤ ‖w‖ := by
  have h1 := norm_sub_one_lt_of_cutoffNearOne_ne_zero k hB hc h
  constructor
  · have e : (1 + w) = 2 + (w - 1) := by ring
    rw [e]
    have : ‖(2:ℂ)‖ = 2 := by norm_num
    linarith [norm_add_le (2:ℂ) (w - 1)]
  · have := norm_sub_norm_le (1:ℂ) (1 - w)
    rw [sub_sub_cancel, norm_sub_rev, norm_one] at this
    linarith

lemma norm_cutoffShearTerm_le (hB : BasicCutoffProperties) (hc : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 100) (z w : ℂ) :
    ‖cutoffShearTerm k z w‖ ≤ 5 / 2 * k.cutoffNearOne w * ‖z‖ := by
  by_cases h : k.cutoffNearOne w = 0
  · simp [cutoffShearTerm, h]
  · have h1 := (norm_bounds_of_cutoffNearOne_ne_zero k hB hc hc1 h).1
    have ht := cutoffNearOne_nonneg_and_le_one k hB w
    unfold cutoffShearTerm
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have h0 : 0 ≤ k.cutoffNearOne w * ‖z‖ := mul_nonneg ht.1 (norm_nonneg z)
    nlinarith [mul_le_mul_of_nonneg_left h1 h0]

lemma norm_cutoffShearTerm_le_of_norm_lt_sq (hB : BasicCutoffProperties) (hc : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 100) {z : ℂ} (hz : ‖z‖ < k.cutoffRadius ^ 2)
    (w : ℂ) : ‖cutoffShearTerm k z w‖ ≤ 1 / 1000 := by
  have h := norm_cutoffShearTerm_le k hB hc hc1 z w
  have ht := cutoffNearOne_nonneg_and_le_one k hB w
  have h2 : k.cutoffNearOne w * ‖z‖ ≤ ‖z‖ := mul_le_of_le_one_left (norm_nonneg z) ht.2
  have c2 : k.cutoffRadius ^ 2 < 1 / 10000 := by nlinarith
  nlinarith

lemma le_norm_four_sub_cutoffShearTerm (hB : BasicCutoffProperties) (hc : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 100) {z : ℂ} (hz : ‖z‖ < k.cutoffRadius ^ 2)
    (w : ℂ) : 7 / 2 ≤ ‖4 - cutoffShearTerm k z w‖ := by
  have h := norm_cutoffShearTerm_le_of_norm_lt_sq k hB hc hc1 hz w
  have h4 := norm_sub_norm_le (4:ℂ) (cutoffShearTerm k z w)
  have : ‖(4:ℂ)‖ = 4 := by norm_num
  linarith

lemma four_sub_cutoffShearTerm_ne_zero (hB : BasicCutoffProperties) (hc : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 100) {z : ℂ} (hz : ‖z‖ < k.cutoffRadius ^ 2)
    (w : ℂ) : 4 - cutoffShearTerm k z w ≠ 0 := by
  intro h0
  have := le_norm_four_sub_cutoffShearTerm k hB hc hc1 hz w
  rw [h0, norm_zero] at this
  linarith

lemma tubeShear_sub_self (z w : ℂ) (hd : 4 - cutoffShearTerm k z w ≠ 0) :
    k.tubeShear z w - w = cutoffShearTerm k z w * (1 + w) / (4 - cutoffShearTerm k z w) := by
  rw [tubeShear_eq, div_sub' hd]
  congr 1
  ring

lemma norm_tubeShear_sub_self_le (hB : BasicCutoffProperties) (hc : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 100) {z : ℂ} (hz : ‖z‖ < k.cutoffRadius ^ 2)
    (w : ℂ) : ‖k.tubeShear z w - w‖ ≤ 2 * k.cutoffNearOne w * ‖z‖ := by
  have hd := four_sub_cutoffShearTerm_ne_zero k hB hc hc1 hz w
  rw [tubeShear_sub_self k z w hd]
  by_cases h : k.cutoffNearOne w = 0
  · simp [cutoffShearTerm, h]
  · have h1 := (norm_bounds_of_cutoffNearOne_ne_zero k hB hc hc1 h).1
    have ht := cutoffNearOne_nonneg_and_le_one k hB w
    have haa := norm_cutoffShearTerm_le k hB hc hc1 z w
    have hden := le_norm_four_sub_cutoffShearTerm k hB hc hc1 hz w
    have h0 : 0 ≤ k.cutoffNearOne w * ‖z‖ := mul_nonneg ht.1 (norm_nonneg z)
    rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
    calc ‖cutoffShearTerm k z w‖ * ‖1 + w‖ ≤ (5 / 2 * k.cutoffNearOne w * ‖z‖) * (5 / 2) :=
          mul_le_mul haa h1 (norm_nonneg _) (by nlinarith)
      _ ≤ 2 * k.cutoffNearOne w * ‖z‖ * (7 / 2) := by nlinarith
      _ ≤ 2 * k.cutoffNearOne w * ‖z‖ * ‖4 - cutoffShearTerm k z w‖ := by
          apply mul_le_mul_of_nonneg_left hden; nlinarith

lemma four_mul_add_cutoffShearTerm_ne_zero (hB : BasicCutoffProperties) (hc : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 100) {z : ℂ} (hz : ‖z‖ < k.cutoffRadius ^ 2)
    {w : ℂ} (hw : w ≠ 0) : 4 * w + cutoffShearTerm k z w ≠ 0 := by
  by_cases h : k.cutoffNearOne w = 0
  · simp [cutoffShearTerm, h, hw]
  · have h1 := (norm_bounds_of_cutoffNearOne_ne_zero k hB hc hc1 h).2
    have haa := norm_cutoffShearTerm_le_of_norm_lt_sq k hB hc hc1 hz w
    intro h0
    have e : 4 * w = - cutoffShearTerm k z w := by linear_combination h0
    have : ‖4 * w‖ = 4 * ‖w‖ := by rw [norm_mul]; norm_num
    rw [e, norm_neg] at this
    linarith

end TubeShear
end FourManifoldQuotient
