import MonopoleEquations.QuotientGluingModel.TubeAtlas
import FourManifoldQuotient.TubeShearCutoffs.BasicCutoffProperties
import FourManifoldQuotient.TubeShearCutoffs.HorizontalTubeCorners

open scoped Manifold ContDiff Topology
open Set Metric Complex FourManifoldQuotient

noncomputable section
namespace MonopoleEquations.HorizontalTubeCorners
open MonopoleEquations.BubbleGluing

def HorizontalTubeBounds (k : Parameters) (a : ℝ) : Prop := ∀ p ∈ horizontalTubeDomain k,
  horizontalTubeChart k p ∈ genericLocus ∧ horizontalZCoord k p ≠ 0 ∧ ‖horizontalZCoord k p‖ < a * k.cutoffRadius ^ 2 ∧ ‖p.1 * horizontalCoefficient k p.2‖ < a ∧
    ‖horizontalZCoord k p - 2 * p.2 * p.1‖ ≤ a * ‖p.2 * p.1‖ ∧ 1 < ‖secondFibration (horizontalTubeChart k p)‖

lemma two_sub_ne_zero_of_norm_lt {c : ℝ} (hc0 : 0 < c) (hc : c < 1 / 8) {z : ℂ} (hz : ‖z‖ < 1 / 8 * c ^ 2) :
    2 - z ≠ 0 := by
  intro h
  have e : z = 2 := by linear_combination -h
  rw [e] at hz
  norm_num at hz
  nlinarith

lemma horizontalTubeChart_eq (k : Parameters) (p : ComplexTwoSpace) :
    horizontalTubeChart k p = (p.2 * (1 - (k.cutoffNearOne p.2 : ℂ) * horizontalZCoord k p / 2), 2 / (2 - horizontalZCoord k p)) := rfl

lemma horizontalZCoord_mul_two_sub_eq (k : Parameters) (p : ComplexTwoSpace) (h : ‖p.1 * horizontalCoefficient k p.2‖ < 1 / 8) :
    horizontalZCoord k p * (2 - p.1 * horizontalCoefficient k p.2) = 4 * p.2 * p.1 := by
  have : (2 : ℂ) - p.1 * horizontalCoefficient k p.2 ≠ 0 := by
    intro h0
    have e : p.1 * horizontalCoefficient k p.2 = 2 := by linear_combination -h0
    rw [e] at h
    norm_num at h
  unfold horizontalZCoord
  exact div_mul_cancel₀ _ this

lemma horizontalCoefficient_of_cutoffNearOne_eq_one (k : Parameters) (w : ℂ) (h : k.cutoffNearOne w = 1) : horizontalCoefficient k w = 1 - 2 * w := by
  unfold horizontalCoefficient
  rw [h]
  push_cast
  ring

lemma norm_sub_one_lt_cutoffRadius_of_eq (k : Parameters) (hc0 : 0 < k.cutoffRadius) (hc : k.cutoffRadius < 1 / 8) (w z z' x : ℂ)
    (hz : ‖z‖ < 1 / 8 * k.cutoffRadius ^ 2) (hz' : ‖z'‖ < 1 / 8 * k.cutoffRadius ^ 2)
    (hx : x = w * (1 - (k.cutoffNearOne w : ℂ) * z / 2)) (hy : 2 * x + z' = 2 - z) : ‖w - 1‖ < k.cutoffRadius := by
  have hch : 0 ≤ k.cutoffNearOne w ∧ k.cutoffNearOne w ≤ 1 := basicCutoffProperties_holds.smoothCutoff_mem_unitInterval _
  have e1 : w - 1 = -(z + z') / 2 + w * ((k.cutoffNearOne w : ℂ) * z / 2) := by
    linear_combination hy / 2 - hx
  have n2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have e2 : ‖w * ((k.cutoffNearOne w : ℂ) * z / 2)‖ ≤ ‖w‖ * (‖z‖ / 2) := by
    rw [norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hch.1, n2]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg w)
    have := norm_nonneg z
    have : k.cutoffNearOne w * ‖z‖ ≤ ‖z‖ := by nlinarith
    linarith
  have e3 : ‖-(z + z') / 2‖ ≤ (‖z‖ + ‖z'‖) / 2 := by
    rw [norm_div, norm_neg, n2]
    have := norm_add_le z z'
    linarith
  have e4 : ‖w - 1‖ ≤ (‖z‖ + ‖z'‖) / 2 + ‖w‖ * (‖z‖ / 2) := by
    rw [e1]; exact (norm_add_le _ _).trans (add_le_add e3 e2)
  have e5 : ‖w‖ ≤ 1 + ‖w - 1‖ := by
    have := norm_add_le (w - 1) 1
    rw [sub_add_cancel, norm_one] at this
    linarith
  have e6 : ‖w‖ * ‖z‖ ≤ (1 + ‖w - 1‖) * (1 / 8 * k.cutoffRadius ^ 2) :=
    mul_le_mul e5 hz.le (norm_nonneg _) (by positivity)
  have hnz := norm_nonneg z
  have hw1 := norm_nonneg (w - 1)
  by_contra hcon
  rw [not_lt] at hcon
  have hc2 : k.cutoffRadius ^ 2 < k.cutoffRadius := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hcon (by positivity : (0 : ℝ) ≤ k.cutoffRadius ^ 2)]

lemma eq_neg_localCoordAtOne_of_corner_equations {w w' z z' n : ℂ} (hz2' : 2 - z' ≠ 0) (h1' : w' + 1 ≠ 0)
    (E : z * (2 - n * (1 - 2 * w)) = 4 * w * n)
    (hx : w * (1 - z / 2) = w' * (1 - z' / 2)) (hy : 2 * (w * (1 - z / 2)) + z' = 2 - z) :
    n = -localCoordAtOne w' := by
  have E1 : z' = (2 - z) * (1 - w) := by linear_combination hy
  have E2 : z = (2 - z') * (1 - w') := by linear_combination hy - 2 * hx
  have key : n * (w' + 1) = -(2 * (w' - 1)) := by
    apply mul_right_cancel₀ hz2'
    linear_combination (-1 : ℂ) * E - 2 * n * E1 + (n + 2) * E2
  unfold localCoordAtOne
  rw [← neg_div, eq_div_iff h1']
  exact key

lemma corner_equations_of_eq_neg_localCoordAtOne {w w' z z' n n' : ℂ} (h1 : w + 1 ≠ 0) (h1' : w' + 1 ≠ 0) (hD : w + w' - w * w' ≠ 0)
    (E : z * (2 - n * (1 - 2 * w)) = 4 * w * n) (E' : z' * (2 - n' * (1 - 2 * w')) = 4 * w' * n')
    (hn : n = -localCoordAtOne w') (hn' : n' = -localCoordAtOne w) :
    w * (1 - z / 2) = w' * (1 - z' / 2) ∧ 2 * (w * (1 - z / 2)) + z' = 2 - z := by
  have K : n * (w' + 1) = -(2 * (w' - 1)) := by rw [hn]; unfold localCoordAtOne; field_simp
  have K' : n' * (w + 1) = -(2 * (w - 1)) := by rw [hn']; unfold localCoordAtOne; field_simp
  have hzw : z * (w + w' - w * w') = 2 * w * (1 - w') := by
    linear_combination ((w' + 1) * E + (z * (1 - 2 * w) + 4 * w) * K) / 4
  have hzw' : z' * (w + w' - w * w') = 2 * w' * (1 - w) := by
    linear_combination ((w + 1) * E' + (z' * (1 - 2 * w') + 4 * w') * K') / 4
  constructor
  · apply mul_right_cancel₀ hD
    linear_combination (-w / 2) * hzw + (w' / 2) * hzw'
  · apply mul_right_cancel₀ hD
    linear_combination (1 - w) * hzw + hzw'

end MonopoleEquations.HorizontalTubeCorners
