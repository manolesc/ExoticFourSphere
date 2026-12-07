import MonopoleEquations.QuotientGluingModel.QuotientModelGluedPairs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.MeridianConstruction
open MonopoleEquations.BubbleGluing

def bubbleMap (a : ℝ) (ζ : ℂ) : ℂ := (2 * conj ζ - a) / (2 * conj ζ + a)

lemma horizontalNegBaseCoord_eq_bubbleMap (g : GluingData) (ζ : ℂ) : g.horizontalNegBaseCoord ζ = bubbleMap (g.expNegDepth ^ 2) ζ := by
  unfold GluingData.horizontalNegBaseCoord bubbleMap; push_cast; rfl

lemma two_mul_conj_add_ne_zero {a : ℝ} (ha : 0 < a) {ζ : ℂ} (hζ : ‖ζ‖ ≤ a / 100) : 2 * conj ζ + (a : ℂ) ≠ 0 := by
  intro h
  have e : (a : ℂ) = -(2 * conj ζ) := by linear_combination h
  have : ‖(a : ℂ)‖ = 2 * ‖ζ‖ := by rw [e, norm_neg, norm_mul, Complex.norm_conj]; norm_num
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha] at this
  linarith

lemma le_norm_two_mul_conj_add {a : ℝ} (ha : 0 < a) {ζ : ℂ} (hζ : ‖ζ‖ ≤ a / 100) : 49 / 50 * a ≤ ‖2 * conj ζ + (a : ℂ)‖ := by
  have h1 : ‖(a : ℂ)‖ ≤ ‖2 * conj ζ + (a : ℂ)‖ + ‖2 * conj ζ‖ := by
    have := norm_sub_le (2 * conj ζ + (a : ℂ)) (2 * conj ζ)
    simpa using this
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, norm_mul, Complex.norm_conj] at h1
  norm_num at h1
  linarith

lemma bubbleMap_add_one {a : ℝ} (ha : 0 < a) {ζ : ℂ} (hζ : ‖ζ‖ ≤ a / 100) :
    bubbleMap a ζ + 1 = 4 * conj ζ / (2 * conj ζ + a) := by
  unfold bubbleMap; have := two_mul_conj_add_ne_zero ha hζ; field_simp; ring

lemma norm_bubbleMap_add_one_le {a : ℝ} (ha : 0 < a) {ζ : ℂ} (hζ : ‖ζ‖ ≤ a / 100) : ‖bubbleMap a ζ + 1‖ ≤ 1 / 20 := by
  rw [bubbleMap_add_one ha hζ, norm_div, norm_mul, Complex.norm_conj]
  have h1 := le_norm_two_mul_conj_add ha hζ
  rw [div_le_iff₀ (by linarith)]
  norm_num; nlinarith

lemma localCoordAtOne_bubbleMap {a : ℝ} (ha : 0 < a) {ζ : ℂ} (hζ : ‖ζ‖ ≤ a / 100) (h0 : ζ ≠ 0) :
    localCoordAtOne (bubbleMap a ζ) = -(a : ℂ) / conj ζ := by
  have hd := two_mul_conj_add_ne_zero ha hζ
  have hc : conj ζ ≠ 0 := by simpa using h0
  have e1 : bubbleMap a ζ - 1 = -2 * a / (2 * conj ζ + a) := by unfold bubbleMap; field_simp; ring
  have e2 := bubbleMap_add_one ha hζ
  unfold localCoordAtOne; rw [e1, e2]; field_simp; ring

lemma logNorm_localCoordAtOne_bubbleMap_nonneg {a : ℝ} (ha : 0 < a) {ζ : ℂ} (hζ : ‖ζ‖ ≤ a / 100) : 0 ≤ logNorm (localCoordAtOne (bubbleMap a ζ)) := by
  by_cases h0 : ζ = 0
  · subst h0
    have : bubbleMap a 0 = -1 := by
      unfold bubbleMap; simp; rw [neg_div, div_self (by exact_mod_cast ha.ne')]
    rw [this]; simp [localCoordAtOne, logNorm]
  · rw [localCoordAtOne_bubbleMap ha hζ h0]; unfold logNorm; apply Real.log_nonneg
    rw [norm_div, norm_neg, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha,
      le_div_iff₀ (norm_pos_iff.2 h0)]
    linarith

lemma bubbleMap_neg_conj (a : ℝ) (ζ : ℂ) : bubbleMap a (-conj ζ) = (conj (bubbleMap a ζ))⁻¹ := by
  unfold bubbleMap
  simp only [map_neg, Complex.conj_conj, map_div₀, map_sub, map_add, map_mul, Complex.conj_ofReal,
    map_ofNat, inv_div]
  rw [← neg_div_neg_eq]; ring_nf

lemma one_lt_norm_bubbleMap {a : ℝ} (ha : 0 < a) {ζ : ℂ} (hζ : ‖ζ‖ ≤ a / 100) (hre : ζ.re < 0) : 1 < ‖bubbleMap a ζ‖ := by
  have hd := two_mul_conj_add_ne_zero ha hζ
  unfold bubbleMap
  rw [norm_div, one_lt_div (norm_pos_iff.2 hd)]
  have key : Complex.normSq (2 * conj ζ + a) < Complex.normSq (2 * conj ζ - a) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    norm_num; nlinarith
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at key
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) key

lemma localCoordAtOne_inv_conj (E : ℂ) (hE : E ≠ 0) : localCoordAtOne (conj E)⁻¹ = -conj (localCoordAtOne E) := by
  have hc : conj E ≠ 0 := by simpa using hE
  unfold localCoordAtOne
  simp only [map_div₀, map_mul, map_sub, map_add, map_one, map_ofNat]
  rw [show (conj E)⁻¹ - 1 = (1 - conj E) / conj E by field_simp,
    show (conj E)⁻¹ + 1 = (1 + conj E) / conj E by field_simp]
  rw [mul_div_assoc', div_div_div_cancel_right₀ hc]; ring

lemma re_localCoordAtOne_neg_of_norm_lt_one (E : ℂ) (h : ‖E‖ < 1) : (localCoordAtOne E).re < 0 := by
  have hE : E + 1 ≠ 0 := by
    intro e; have : E = -1 := by linear_combination e
    rw [this] at h; simp at h
  have hp : 0 < Complex.normSq (E + 1) := Complex.normSq_pos.2 hE
  have hn : E.re * E.re + E.im * E.im < 1 := by
    have := Complex.normSq_eq_norm_sq E
    rw [Complex.normSq_apply] at this; rw [this]; nlinarith [norm_nonneg E]
  unfold localCoordAtOne
  rw [Complex.div_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im]
  norm_num
  rw [← add_div]; apply div_neg_of_neg_of_pos _ hp; nlinarith

lemma ne_zero_and_re_neg_of_norm_add_one_le {w : ℂ} (hw : ‖w + 1‖ ≤ 1 / 20) :
    w ≠ 0 ∧ w ≠ 1 ∧ w.re < 0 ∧ 0 < (-w⁻¹).re ∧ |logNorm w| ≤ 1 / 10 ∧ 1 ≤ ‖w - 1‖ := by
  have hre : |w.re + 1| ≤ 1 / 20 := by
    have := Complex.abs_re_le_norm (w + 1); simpa using this.trans hw
  have hre' := abs_le.1 hre
  have hn1 : ‖w‖ ≤ 21 / 20 := by
    have := norm_sub_le (w + 1) 1; simp at this; linarith
  have hn2 : 19 / 20 ≤ ‖w‖ := by
    have h : ‖(w + 1) - w‖ ≤ ‖w + 1‖ + ‖w‖ := norm_sub_le _ _
    rw [add_sub_cancel_left, norm_one] at h; linarith
  have w0 : w ≠ 0 := by intro h; rw [h] at hn2; simp at hn2; linarith
  refine ⟨w0, ?_, by linarith, ?_, ?_, ?_⟩
  · intro h; rw [h] at hre'; norm_num at hre'
  · rw [Complex.neg_re, Complex.inv_re]
    have : 0 < Complex.normSq w := Complex.normSq_pos.2 w0
    rw [neg_pos]; exact div_neg_of_neg_of_pos (by linarith) this
  · unfold logNorm
    have hp : 0 < ‖w‖ := by linarith
    rw [abs_le]; constructor
    · have := Real.one_sub_inv_le_log_of_pos hp
      have : 1 - ‖w‖⁻¹ ≥ -(1 / 10) := by
        rw [ge_iff_le, neg_le_sub_iff_le_add, inv_le_comm₀ hp (by norm_num)]; norm_num; linarith
      linarith
    · linarith [Real.log_le_sub_one_of_pos hp]
  · have := Complex.abs_re_le_norm (w - 1); simp at this
    have : |w.re - 1| ≥ 1 := by rw [abs_of_neg (by linarith)]; linarith
    linarith

lemma cutoffNearOne_eq_zero_of_one_le_norm_sub_one (k : Parameters) (hc0 : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 1000) {w : ℂ} (hw : 1 ≤ ‖w - 1‖) : k.cutoffNearOne w = 0 := by
  unfold Parameters.cutoffNearOne smoothCutoff
  apply Real.smoothTransition.zero_of_nonpos
  rw [Complex.normSq_eq_norm_sq, sub_nonpos, le_div_iff₀ (by positivity)]
  nlinarith

lemma normalizedTubeChart_horizontalNeg_fst (g : GluingData) (P w : ℂ) (hbt : g.twists.radialTwist (logNorm w) = 0) (hchi : g.params.cutoffNearOne w = 0) :
    (g.normalizedTubeChart .horizontalNeg (P, w)).1 = -w⁻¹ := by
  simp [GluingData.normalizedTubeChart, tubeChart, negInversionSymmetry, deckInvolution, inversionSymmetry, negationSymmetry, horizontalTubeChart, GluingData.fromNormalized, hbt, hchi]

end MonopoleEquations.MeridianConstruction
