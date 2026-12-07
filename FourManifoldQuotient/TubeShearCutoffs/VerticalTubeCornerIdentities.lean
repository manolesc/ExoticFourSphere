import FourManifoldQuotient.TubeShearCutoffs.CutoffShearAndTubeProperties

open scoped Topology
open Set Metric Complex

noncomputable section
namespace FourManifoldQuotient
namespace VerticalTubeCornerCompatibility

def negLocalCoordAtOne (f : ℂ) : ℂ := 2 * (1 - f) / (1 + f)

lemma localCoordAtOne_eq_neg (f : ℂ) : localCoordAtOne f = - negLocalCoordAtOne f := by unfold localCoordAtOne negLocalCoordAtOne; ring

lemma deckInvolution_fst (u : ComplexTwoSpace) : (deckInvolution u).1 = u.1 := rfl
lemma deckInvolution_snd (u : ComplexTwoSpace) : (deckInvolution u).2 = u.2 / ((1 + u.1) * u.2 - 1) := rfl

lemma tube_snd_eq_deck_iff_mul_eq_sq (x z z' : ℂ) (hx : x ≠ 0) (hb : 2 - z + x ≠ 0) (hb' : 2 - z' + x ≠ 0)
    (hden : (1 + x) * (-2 * (z' - x) / (x * (2 - z' + x))) - 1 ≠ 0) :
    -2 * (z - x) / (x * (2 - z + x)) =
      -2 * (z' - x) / (x * (2 - z' + x)) / ((1 + x) * (-2 * (z' - x) / (x * (2 - z' + x))) - 1)
    ↔ z * z' = x ^ 2 := by
  have hxb' : x * (2 - z' + x) ≠ 0 := mul_ne_zero hx hb'
  have hD : (1 + x) * (-2 * (z' - x) / (x * (2 - z' + x))) - 1
      = (-2 * (1 + x) * (z' - x) - x * (2 - z' + x)) / (x * (2 - z' + x)) := by
    field_simp
  have hDne : -2 * (1 + x) * (z' - x) - x * (2 - z' + x) ≠ 0 := by
    intro h0; apply hden; rw [hD, h0, zero_div]
  rw [hD, div_div_div_cancel_right₀ hxb', div_eq_div_iff (mul_ne_zero hx hb) hDne]
  constructor
  · intro h; linear_combination h / 4
  · intro h; linear_combination 4 * h

lemma ne_inv_of_norm_lt_one (x x' : ℂ) (h1 : ‖x‖ < 1) (h2 : ‖x'‖ < 1) (hx' : x' ≠ 0) : x ≠ x'⁻¹ := by
  intro h
  have e : x * x' = 1 := by rw [h, inv_mul_cancel₀ hx']
  have e2 : ‖x‖ * ‖x'‖ = 1 := by rw [← norm_mul, e, norm_one]
  nlinarith [norm_nonneg x, norm_nonneg x']

lemma verticalTube_fst (k : Parameters) (p : ComplexTwoSpace) :
    (k.verticalTube p).1 = p.1 * ((Real.exp (-k.neckLength) * Real.sqrt (k.interpolatedNorm p.2) : ℝ) : ℂ) := rfl

lemma verticalTube_snd (k : Parameters) (p : ComplexTwoSpace) : (k.verticalTube p).2 =
    -2 * (2 * (1 - p.2) - (k.cutoffNearOne p.2 : ℂ) * (k.verticalTube p).1 * (1 + p.2)) /
      ((k.verticalTube p).1 * (4 * p.2 + (k.cutoffNearOne p.2 : ℂ) * (k.verticalTube p).1 * (1 + p.2))) := rfl

lemma four_mul_add_mul_one_add_eq_mul (f x : ℂ) (hf : 1 + f ≠ 0) :
    4 * f + x * (1 + f) = (1 + f) * (2 - negLocalCoordAtOne f + x) := by
  unfold negLocalCoordAtOne; field_simp; ring

lemma two_mul_one_sub_sub_mul_one_add_eq_mul (f x : ℂ) (hf : 1 + f ≠ 0) :
    2 * (1 - f) - x * (1 + f) = (1 + f) * (negLocalCoordAtOne f - x) := by
  unfold negLocalCoordAtOne; field_simp

lemma verticalTube_snd_of_cutoffNearOne_eq_one (k : Parameters) (p : ComplexTwoSpace) (hc : k.cutoffNearOne p.2 = 1) (hf : 1 + p.2 ≠ 0) :
    (k.verticalTube p).2 = -2 * (negLocalCoordAtOne p.2 - (k.verticalTube p).1) /
      ((k.verticalTube p).1 * (2 - negLocalCoordAtOne p.2 + (k.verticalTube p).1)) := by
  rw [verticalTube_snd, hc, Complex.ofReal_one, one_mul, two_mul_one_sub_sub_mul_one_add_eq_mul _ _ hf, four_mul_add_mul_one_add_eq_mul _ _ hf,
    show -2 * ((1 + p.2) * (negLocalCoordAtOne p.2 - (k.verticalTube p).1)) =
      (1 + p.2) * (-2 * (negLocalCoordAtOne p.2 - (k.verticalTube p).1)) by ring,
    show (k.verticalTube p).1 * ((1 + p.2) * (2 - negLocalCoordAtOne p.2 + (k.verticalTube p).1)) =
      (1 + p.2) * ((k.verticalTube p).1 * (2 - negLocalCoordAtOne p.2 + (k.verticalTube p).1)) by ring,
    mul_div_mul_left _ _ hf]

end VerticalTubeCornerCompatibility
end FourManifoldQuotient
