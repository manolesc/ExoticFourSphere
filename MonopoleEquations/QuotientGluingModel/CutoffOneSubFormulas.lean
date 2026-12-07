import MonopoleEquations.QuotientGluingModel.CutoffFunctions
import FourManifoldQuotient.TubeShearCutoffs.CutoffOneSubEstimates
open scoped ContDiff Topology ComplexConjugate
open Set Complex FourManifoldQuotient FourManifoldQuotient.CutoffNearOne
noncomputable section
namespace MonopoleEquations.CutoffProfile
open MonopoleEquations.BubbleGluing

lemma norm_normalizationNumerator_bounds_of_ne_zero (w : ℂ) (hw : w ≠ 0) :
    9 / 10 * ‖1 - w‖ ≤ ‖normalizationNumerator w‖ ∧ ‖normalizationNumerator w‖ ≤ 11 / 10 * ‖1 - w‖ := by
  have h0 : ‖1 - w‖ = ‖w - 1‖ := norm_sub_rev _ _
  have h1 := one_sub_norm_le_norm_sub_one w; have h2 := norm_sub_one_le_norm_sub_one w; have h3 := norm_sub_one_le_norm_add_one w
  rcases le_or_gt ‖w‖ (1 / 50) with h | h
  · have hA := cutoffVanishingAtInfinity_eq_one_of_norm_le w hw (by linarith)
    have hb := cutoffVanishingAtZero_mem_Icc w
    have e : normalizationNumerator w = 1 - (cutoffVanishingAtZero w : ℂ) * w := by simp [normalizationNumerator, hA]
    have hbw : ‖(cutoffVanishingAtZero w : ℂ) * w‖ ≤ ‖w‖ := norm_ofReal_mul_le _ _ hb.1 hb.2
    have x1 := norm_sub_norm_le (1 : ℂ) ((cutoffVanishingAtZero w : ℂ) * w)
    have x2 := norm_sub_le (1 : ℂ) ((cutoffVanishingAtZero w : ℂ) * w)
    rw [e]; simp only [norm_one] at x1 x2
    constructor <;> nlinarith [norm_nonneg w]
  rcases le_or_gt ‖w‖ 50 with h' | h'
  · have e : normalizationNumerator w = 1 - w := by simp [normalizationNumerator, cutoffVanishingAtInfinity_eq_one_of_norm_le w hw h', cutoffVanishingAtZero_eq_one_of_le_norm w h.le]
    rw [e]; constructor <;> nlinarith [norm_nonneg (w - 1)]
  · have ha := cutoffVanishingAtInfinity_mem_Icc w
    have e : normalizationNumerator w = (cutoffVanishingAtInfinity w : ℂ) - w := by simp [normalizationNumerator, cutoffVanishingAtZero_eq_one_of_le_norm w (by linarith)]
    have x1 := norm_sub_norm_le w (cutoffVanishingAtInfinity w : ℂ)
    have x2 := norm_sub_le w (cutoffVanishingAtInfinity w : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg ha.1] at x1 x2
    rw [e, norm_sub_rev (cutoffVanishingAtInfinity w : ℂ) w]; constructor <;> nlinarith

lemma norm_cutoffOneSub_bounds_of_ne_zero (w : ℂ) (hw : w ≠ 0) : ‖1 - w‖ / 2 ≤ ‖cutoffOneSubAtThreePoints w‖ ∧ ‖cutoffOneSubAtThreePoints w‖ ≤ 2 * ‖1 - w‖ := by
  rw [cutoffOneSub_eq_div, norm_div]
  obtain ⟨a, b⟩ := norm_normalizationNumerator_bounds_of_ne_zero w hw
  obtain ⟨c, d⟩ := norm_normalizationDenominator_mem_Icc w
  have hd : 0 < ‖normalizationDenominator w‖ := by linarith
  have h0 := norm_nonneg (1 - w)
  constructor
  · rw [le_div_iff₀ hd]; nlinarith
  · rw [div_le_iff₀ hd]; nlinarith

lemma cutoffOneSub_ne_zero (w : ℂ) (hw : w ≠ 0) (hw1 : w ≠ 1) : cutoffOneSubAtThreePoints w ≠ 0 := by
  intro h
  have := (norm_cutoffOneSub_bounds_of_ne_zero w hw).1
  rw [h, norm_zero] at this
  have : 0 < ‖1 - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hw1))
  linarith

lemma cutoffOneSub_eq_one_of_norm_le (w : ℂ) (hw : w ≠ 0) (h : ‖w‖ ≤ cutoffRadius) : cutoffOneSubAtThreePoints w = 1 := by
  unfold cutoffRadius at h
  have h1 := one_sub_norm_le_norm_sub_one w
  rw [cutoffOneSub_eq_div, normalizationNumerator, normalizationDenominator, cutoffVanishingAtInfinity_eq_one_of_norm_le w hw (by linarith), cutoffVanishingAtZero_eq_zero_of_norm_le w h, cutoffSupportedNearOne_eq_zero_of_le_norm_sub w (by linarith)]; simp

lemma cutoffOneSub_eq_neg_of_le_norm (w : ℂ) (h : cutoffRadius⁻¹ ≤ ‖w‖) : cutoffOneSubAtThreePoints w = -w := by
  unfold cutoffRadius at h; norm_num at h
  have h2 := norm_sub_one_le_norm_sub_one w
  rw [cutoffOneSub_eq_div, normalizationNumerator, normalizationDenominator, cutoffVanishingAtInfinity_eq_zero_of_le_norm w h, cutoffVanishingAtZero_eq_one_of_le_norm w (by linarith), cutoffSupportedNearOne_eq_zero_of_le_norm_sub w (by linarith)]; simp

lemma cutoffOneSub_eq_neg_localCoordAtOne (w : ℂ) (h : ‖w - 1‖ ≤ cutoffRadius) : cutoffOneSubAtThreePoints w = -localCoordAtOne w := by
  unfold cutoffRadius at h
  have h2 := norm_sub_one_le_norm_sub_one w; have h1 := one_sub_norm_le_norm_sub_one w
  have hw : w ≠ 0 := by rintro rfl; norm_num at h
  have hw1 : w + 1 ≠ 0 := by
    intro h0; have : w = -1 := by linear_combination h0
    rw [this] at h; norm_num at h
  rw [cutoffOneSub_eq_div, normalizationNumerator, normalizationDenominator, cutoffVanishingAtInfinity_eq_one_of_norm_le w hw (by linarith), cutoffVanishingAtZero_eq_one_of_le_norm w (by linarith), cutoffSupportedNearOne_eq_one_of_norm_sub_le w h, localCoordAtOne]
  simp only [Complex.ofReal_one]
  have : (1 : ℂ) - 1 * (1 - w) / 2 = (w + 1) / 2 := by ring
  rw [this]; field_simp; ring

lemma cutoffOneSub_eq_one_sub (w : ℂ) (h1 : 2 * cutoffRadius ≤ ‖w‖) (h2 : ‖w‖ ≤ (2 * cutoffRadius)⁻¹) (h3 : 2 * cutoffRadius ≤ ‖w - 1‖) :
    cutoffOneSubAtThreePoints w = 1 - w := by
  unfold cutoffRadius at h1 h2 h3; norm_num at h1 h2 h3
  have hw : w ≠ 0 := by rintro rfl; simp at h1; linarith
  rw [cutoffOneSub_eq_div, normalizationNumerator, normalizationDenominator, cutoffVanishingAtInfinity_eq_one_of_norm_le w hw h2, cutoffVanishingAtZero_eq_one_of_le_norm w h1, cutoffSupportedNearOne_eq_zero_of_le_norm_sub w h3]; simp

lemma cutoffOneSub_conj (w : ℂ) : cutoffOneSubAtThreePoints (conj w) = conj (cutoffOneSubAtThreePoints w) := by
  have a : cutoffVanishingAtInfinity (conj w) = cutoffVanishingAtInfinity w := by simp [cutoffVanishingAtInfinity]
  have b : cutoffVanishingAtZero (conj w) = cutoffVanishingAtZero w := by simp [cutoffVanishingAtZero]
  have c : cutoffSupportedNearOne (conj w) = cutoffSupportedNearOne w := by
    unfold cutoffSupportedNearOne
    rw [show conj w - 1 = conj (w - 1) by simp, RCLike.norm_conj]
  rw [cutoffOneSub_eq_div, cutoffOneSub_eq_div, map_div₀, normalizationNumerator, normalizationDenominator, normalizationNumerator, normalizationDenominator, a, b, c]
  simp [map_ofNat]

end MonopoleEquations.CutoffProfile
