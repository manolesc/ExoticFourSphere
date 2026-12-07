import FourManifoldQuotient.TubeShearCutoffs.CutoffShearAndTubeProperties

open scoped Manifold ContDiff Topology
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient
namespace VerticalHorizontalTubeCorners

theorem two_sub_ne_zero_of_norm_lt {n : ℂ} (hn : ‖n‖ < 1 / 100) : (2 : ℂ) - n ≠ 0 := by
  intro h
  have : n = 2 := by linear_combination -h
  rw [this] at hn; norm_num at hn

theorem two_add_ne_zero_of_norm_lt {n : ℂ} (hn : ‖n‖ < 1 / 100) : (2 : ℂ) + n ≠ 0 := by
  intro h
  have : n = -2 := by linear_combination h
  rw [this] at hn; norm_num at hn

theorem two_add_mul_add_mul_ne_zero {n w : ℂ} (hn1 : ‖n‖ < 1 / 100) (hw1 : ‖w‖ < 1 / 100) (a b : ℂ)
    (ha : ‖a‖ ≤ 3) (hb : ‖b‖ ≤ 3) : (2 : ℂ) + a * n + b * w ≠ 0 := by
  intro h
  have e : (2 : ℂ) = -(a * n) - b * w := by linear_combination h
  have : ‖(2 : ℂ)‖ ≤ ‖a‖ * ‖n‖ + ‖b‖ * ‖w‖ := by
    rw [e]; refine (norm_sub_le _ _).trans ?_; rw [norm_neg, norm_mul, norm_mul]
  norm_num at this
  nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg n, norm_nonneg w]

theorem two_div_two_sub_eq {w n : ℂ} (hn1 : ‖n‖ < 1 / 100) (hw1 : ‖w‖ < 1 / 100) :
    (2 : ℂ) / (2 - 4 * w * n / (2 - n)) = (2 - n) / (2 - n - 2 * w * n) := by
  have h1 := two_sub_ne_zero_of_norm_lt hn1
  have hD : (2 : ℂ) - n - 2 * w * n ≠ 0 := by
    have := two_add_mul_add_mul_ne_zero hn1 hw1 (-1) (-2 * n) (by norm_num) (by
      rw [norm_mul]; norm_num; linarith)
    convert this using 1; ring
  rw [div_eq_div_iff _ hD]
  · field_simp; ring
  · intro h0
    apply hD
    field_simp at h0
    linear_combination h0 / 2

theorem deckInvolution_mk_two_div_eq {w n : ℂ} (hw : w ≠ 0) (hn1 : ‖n‖ < 1 / 100) (hw1 : ‖w‖ < 1 / 100) :
    deckInvolution (w, 2 / (2 - 4 * w * n / (2 - n))) = (w, (2 - n) / (w * (2 + n))) := by
  have h2 := two_add_ne_zero_of_norm_lt hn1
  have hD : (2 : ℂ) - n - 2 * w * n ≠ 0 := by
    have := two_add_mul_add_mul_ne_zero hn1 hw1 (-1) (-2 * n) (by norm_num) (by
      rw [norm_mul]; norm_num; linarith)
    convert this using 1; ring
  rw [two_div_two_sub_eq hn1 hw1]
  simp only [deckInvolution]
  generalize hd : (2 : ℂ) - n - 2 * w * n = d at hD ⊢
  congr 1
  rw [show (1 + w) * ((2 - n) / d) - 1 = w * (2 + n) / d by
    field_simp; rw [← hd]; ring]
  field_simp

theorem rulingCoordinate_mk_div_eq {w n : ℂ} (hw : w ≠ 0) (hn : n ≠ 0) (hn1 : ‖n‖ < 1 / 100) :
    rulingCoordinate (w, (2 - n) / (w * (2 + n))) = (2 + n) / (2 * n) := by
  have h2 := two_add_ne_zero_of_norm_lt hn1
  simp only [rulingCoordinate]
  rw [show (1 : ℂ) - w * ((2 - n) / (w * (2 + n))) = 2 * n / (2 + n) by field_simp; ring]
  rw [inv_div]

theorem false_of_norm_two_add_div_sub_one_lt_one {n : ℂ} (hn : n ≠ 0) (hn1 : ‖n‖ < 1 / 100) (h : ‖(2 + n) / (2 * n) - 1‖ < 1) : False := by
  have e : (2 + n) / (2 * n) - 1 = (2 - n) / (2 * n) := by field_simp; ring
  rw [e, norm_div, div_lt_one (by simpa using hn)] at h
  have : (2 : ℝ) - ‖n‖ ≤ ‖(2 : ℂ) - n‖ := by
    have := norm_sub_norm_le (2 : ℂ) n; simpa using this
  rw [norm_mul] at h; norm_num at h; linarith

theorem transitionAtInfinity_eq_iff {f n : ℂ} (hn : n ≠ 0) (hn1 : ‖n‖ < 1 / 100) : transitionAtInfinity f = n ↔ f = (2 + n) / (2 * n) := by
  constructor
  · intro h
    simp only [transitionAtInfinity] at h
    have h0 : 2 * f - 1 ≠ 0 := by intro h0; rw [h0, div_zero] at h; exact hn h.symm
    field_simp at h ⊢; linear_combination -h
  · rintro rfl
    simp only [transitionAtInfinity]
    field_simp
    have _hv0 := @FourManifoldQuotient.transitionAtZero.eq_1
    ring

end VerticalHorizontalTubeCorners
end FourManifoldQuotient
