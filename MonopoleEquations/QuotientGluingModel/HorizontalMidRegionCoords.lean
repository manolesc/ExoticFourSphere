import MonopoleEquations.QuotientGluingModel.QuotientModelGluedPairs
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
open scoped ComplexConjugate Real
open Set Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.HorizontalMidRegion
open MonopoleEquations.BubbleGluing

def normalizedTubeCoord (x : ℂ) (ϑ : Circle) : ℂ := (ϑ : ℂ) * conj (unitVector x)
def tubeZCoord (g : GluingData) (q : ℂ × Circle) : ℂ := horizontalZCoord g.params (normalizedTubeCoord q.1 q.2 * (g.expNegDepth : ℂ), q.1)
def reflectedTubeZCoord (g : GluingData) (q : ℂ × Circle) : ℂ :=
  horizontalZCoord g.params (-(conj (normalizedTubeCoord q.1 q.2))⁻¹ * (g.expNegDepth : ℂ), conj q.1) / conj q.1

theorem norm_unitVector {z : ℂ} (hz : z ≠ 0) : ‖unitVector z‖ = 1 := by
  have : (‖z‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hz
  simp [unitVector, this]

theorem mul_conj_unitVector {x : ℂ} (hx : x ≠ 0) : x * conj (unitVector x) = ((‖x‖ : ℝ) : ℂ) := by
  have h : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
  simp only [unitVector, map_div₀, conj_ofReal]
  rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  field_simp

theorem norm_normalizedTubeCoord {x : ℂ} (hx : x ≠ 0) (ϑ : Circle) : ‖normalizedTubeCoord x ϑ‖ = 1 := by
  simp only [normalizedTubeCoord, norm_mul, Circle.norm_coe, Complex.norm_conj, norm_unitVector hx, one_mul]

theorem inv_conj_eq_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : (conj z)⁻¹ = z := by
  apply inv_eq_of_mul_eq_one_left
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; norm_num

theorem negInversionSymmetry_eq_coordChange (a z : ℂ) (ha : a ≠ 0) (hz : z ≠ 0) (h2 : 2 - z ≠ 0) (h3 : 2 - z - 2 * a ≠ 0) :
    negInversionSymmetry (a, 2 / (2 - z)) = coordChange (-1 / a, 1 + -1 / a + z / a) := by
  have h3a : 2 - a * 2 - z ≠ 0 := by intro h; apply h3; linear_combination h
  have h3b : 2 - z - a * 2 ≠ 0 := by intro h; apply h3; linear_combination h
  have e1 : (2 : ℂ) / (2 - z) / (1 - a * (2 / (2 - z))) = 2 / (2 - z - 2 * a) := by
    have : 1 - a * (2 / (2 - z)) = (2 - z - 2 * a) / (2 - z) := by field_simp
    rw [this]; field_simp
  have hf : (1 + (-a)⁻¹) * (-a * (2 / (2 - z - 2 * a))) - 1 = z / (2 - z - 2 * a) := by
    field_simp; ring
  have e2 : 1 + -1 / a + z / a - 1 - -1 / a = z / a := by ring
  simp only [negInversionSymmetry, deckInvolution, inversionSymmetry, negationSymmetry, coordChange, e1, hf, e2]
  ext
  · simp only; field_simp
  · simp only; field_simp

theorem re_ofReal_div_two_sub_pos {r : ℝ} (hr : 0 < r) {a : ℂ} (ha : ‖a‖ < 1) : 0 < ((r : ℂ) / (2 - a)).re := by
  have h1 : 0 < (2 - a).re := by have := re_le_norm a; simp; linarith
  have h2 : (2 - a) ≠ 0 := by intro h; rw [h] at h1; simp at h1
  rw [div_re, ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
  exact div_pos (mul_pos hr h1) (normSq_pos.2 h2)

theorem smoothCutoff_nonneg_and_le_one (t : ℝ) : 0 ≤ smoothCutoff t ∧ smoothCutoff t ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem cutoffNearOne_nonneg_and_le_one (k : Parameters) (w : ℂ) : 0 ≤ k.cutoffNearOne w ∧ k.cutoffNearOne w ≤ 1 := smoothCutoff_nonneg_and_le_one _

theorem norm_cutoffOneSub_le (w : ℂ) : ‖cutoffOneSub w‖ ≤ 1 + ‖w‖ := by
  unfold cutoffOneSub
  obtain ⟨a0, a1⟩ := smoothCutoff_nonneg_and_le_one (16 / normSq w)
  obtain ⟨b0, b1⟩ := smoothCutoff_nonneg_and_le_one (16 * normSq w)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  nlinarith [norm_nonneg w]

theorem norm_horizontalCoefficient_le (k : Parameters) (w : ℂ) : ‖horizontalCoefficient k w‖ ≤ 1 + 2 * ‖w‖ := by
  unfold horizontalCoefficient
  obtain ⟨c0, c1⟩ := cutoffNearOne_nonneg_and_le_one k w
  have h1 : ‖(1 - (k.cutoffNearOne w : ℂ)) * cutoffOneSub w‖ ≤ (1 - k.cutoffNearOne w) * (1 + ‖w‖) := by
    rw [norm_mul, ← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left (norm_cutoffOneSub_le w) (by linarith)
  have h2 : ‖(k.cutoffNearOne w : ℂ) * (1 - 2 * w)‖ ≤ k.cutoffNearOne w * (1 + 2 * ‖w‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg c0]
    refine mul_le_mul_of_nonneg_left ?_ c0
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_ofNat]
  refine (norm_add_le _ _).trans ?_
  nlinarith [norm_nonneg w]

theorem norm_mul_horizontalCoefficient_le (k : Parameters) {ν w : ℂ} {q : ℝ} (hν : ‖ν‖ ≤ q) (hq : q ≤ 1 / 1000) (hw : ‖w‖ ≤ 4) :
    ‖ν * horizontalCoefficient k w‖ ≤ 9 * q := by
  rw [norm_mul]
  have := norm_horizontalCoefficient_le k w
  have h0 : 0 ≤ ‖horizontalCoefficient k w‖ := norm_nonneg _
  nlinarith [norm_nonneg ν]

theorem one_le_norm_two_sub_mul_horizontalCoefficient (k : Parameters) {ν w : ℂ} {q : ℝ} (hν : ‖ν‖ ≤ q) (hq : q ≤ 1 / 1000) (hw : ‖w‖ ≤ 4) :
    1 ≤ ‖2 - ν * horizontalCoefficient k w‖ := by
  have h := norm_mul_horizontalCoefficient_le k hν hq hw
  have := norm_sub_norm_le (2 : ℂ) (ν * horizontalCoefficient k w)
  simp only [Complex.norm_ofNat] at this; linarith

theorem norm_horizontalZCoord_le (k : Parameters) {ν w : ℂ} {q : ℝ} (hν : ‖ν‖ ≤ q) (hq : q ≤ 1 / 1000) (hw : ‖w‖ ≤ 4) :
    ‖horizontalZCoord k (ν, w)‖ ≤ 16 * q := by
  have hd := one_le_norm_two_sub_mul_horizontalCoefficient k hν hq hw
  show ‖4 * w * ν / (2 - ν * horizontalCoefficient k w)‖ ≤ 16 * q
  rw [norm_div, div_le_iff₀ (by linarith), norm_mul, norm_mul, Complex.norm_ofNat]
  have : ‖w‖ * ‖ν‖ ≤ 4 * q := by nlinarith [norm_nonneg w, norm_nonneg ν]
  nlinarith [norm_nonneg w, norm_nonneg ν]

end MonopoleEquations.HorizontalMidRegion
