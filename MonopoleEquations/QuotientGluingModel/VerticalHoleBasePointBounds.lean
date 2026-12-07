import MonopoleEquations.QuotientGluingModel.VerticalHoleBasePoint
open scoped ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.VerticalHoleBasePoint

variable {g : GluingData}

abbrev expNegHalfDepth (g : GluingData) : ℝ := Real.exp (-g.depth / 2)

lemma parameter_bounds_of_cutoffProfileProperties (hP : g.CutoffProfileProperties) : 100000 ≤ g.depth ∧ 0 < g.params.cutoffRadius ∧ g.params.cutoffRadius < 1 / 1000 ∧ 0 < expNegHalfDepth g ∧ expNegHalfDepth g < 1 / 100 ∧
    0 < g.expNegDepth ∧ g.expNegDepth ≤ 1 ∧ Real.log g.expNegDepth = -g.depth ∧ 0 < g.heightUnit := by
  have hL := hP.depth_ge
  obtain ⟨-, hc0, hc1, -⟩ := hP.tubeRadius_bounds
  refine ⟨hL, hc0, hc1, Real.exp_pos _, ?_, Real.exp_pos _, ?_, Real.log_exp _, ?_⟩
  · have := Real.add_one_le_exp (g.depth / 2)
    rw [expNegHalfDepth, show -g.depth / 2 = -(g.depth / 2) by ring, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  · unfold GluingData.expNegDepth; rw [Real.exp_le_one_iff]; linarith
  · unfold GluingData.heightUnit; linarith

lemma cutoffNearOne_eq_zero_of_le_norm_sub_one {w : ℂ} (hc0 : 0 < g.params.cutoffRadius) (hc1 : g.params.cutoffRadius < 1 / 1000) (h : 1 / 4 ≤ ‖w - 1‖) :
    g.params.cutoffNearOne w = 0 := by
  unfold Parameters.cutoffNearOne smoothCutoff
  apply Real.smoothTransition.zero_of_nonpos
  have h2 : 2 * g.params.cutoffRadius ^ 2 ≤ normSq (w - 1) := by
    rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg (w - 1)]
  have : 2 ≤ normSq (w - 1) / g.params.cutoffRadius ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith

lemma neg_two_le_logNorm_of_le_norm {x : ℂ} (h : 1 / 3 ≤ ‖x‖) : -2 ≤ logNorm x := by
  unfold logNorm
  have h3 : Real.log 3 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_le_exp 2; linarith
  have : Real.log (1 / 3) ≤ Real.log ‖x‖ := Real.log_le_log (by norm_num) h
  rw [one_div, Real.log_inv] at this
  linarith

lemma smoothRamp_eq_zero_of_le {s : ℝ} (h : s ≤ 4) : smoothRampFromFour s = 0 := by
  unfold smoothRampFromFour; rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

lemma neckProfileAtZero_eq_zero_of_le_norm {f : ℂ} (h1 : 1 / 3 ≤ ‖localCoordAtOne f‖) (h2 : 1 / 3 ≤ ‖transitionAtZero f‖) : neckProfileAtZero f = 0 := by
  unfold neckProfileAtZero
  rw [smoothRamp_eq_zero_of_le (by linarith [neg_two_le_logNorm_of_le_norm h1]), smoothRamp_eq_zero_of_le (by linarith [neg_two_le_logNorm_of_le_norm h2])]; ring

lemma div_le_norm_div {a b : ℂ} {A B : ℝ} (ha : A ≤ ‖a‖) (hA : 0 ≤ A) (hb : ‖b‖ ≤ B) (hb0 : b ≠ 0) :
    A / B ≤ ‖a / b‖ := by
  rw [norm_div]; exact div_le_div₀ (hA.trans ha) ha (norm_pos_iff.mpr hb0) hb

lemma le_norm_transitionAtZero_and_localCoordAtOne {v : ℂ} (hv : ‖v + 1‖ = 2) (hv1 : v ≠ 1) : 1 / 3 ≤ ‖transitionAtZero (verticalBasePoint v)‖ ∧ 1 / 3 ≤ ‖localCoordAtOne (verticalBasePoint v)‖ := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := norm_bounds_of_norm_add_one_eq_two hv
  obtain ⟨b0, b1, b2⟩ := transition_values_verticalBasePoint hv hv1
  have hv3 : v - 3 ≠ 0 := by
    intro h; rw [show v = 3 by linear_combination h] at hv; norm_num at hv
  have hv0 := ne_zero_of_norm_add_one_eq_two hv
  have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
  constructor
  · rw [b0]
    have := div_le_norm_div (A := 4) (B := 6) (a := 2 * (v + 1)) (by rw [norm_mul, hv, h2n]; norm_num)
      (by norm_num) n4 hv3
    linarith
  · rw [b2]
    have := div_le_norm_div (A := 2) (B := 3) (a := 2) (by rw [h2n]) (by norm_num) n2 hv0
    linarith

lemma neckProfileAtZero_verticalBasePoint {v : ℂ} (hv : ‖v + 1‖ = 2) (hv1 : v ≠ 1) : neckProfileAtZero (verticalBasePoint v) = 0 :=
  neckProfileAtZero_eq_zero_of_le_norm (le_norm_transitionAtZero_and_localCoordAtOne hv hv1).2 (le_norm_transitionAtZero_and_localCoordAtOne hv hv1).1

lemma fromNormalized_vertical_verticalBasePoint {v : ℂ} (hv : ‖v + 1‖ = 2) (hv1 : v ≠ 1) (N : ℂ) :
    g.fromNormalized .verticalDeck (N, verticalBasePoint v) = (N * (expNegHalfDepth g : ℂ), verticalBasePoint v) ∧ g.fromNormalized .verticalInv (N, verticalBasePoint v) = (N * (expNegHalfDepth g : ℂ), verticalBasePoint v) := by
  simp [GluingData.fromNormalized, neckProfileAtZero_verticalBasePoint hv hv1, expNegHalfDepth]

lemma half_le_norm_verticalBasePoint_sub_one {v : ℂ} (hv : ‖v + 1‖ = 2) (hv1 : v ≠ 1) : 1 / 2 ≤ ‖verticalBasePoint v - 1‖ := by
  obtain ⟨n1, -⟩ := norm_bounds_of_norm_add_one_eq_two hv
  have hvm : v - 1 ≠ 0 := sub_ne_zero.mpr hv1
  rw [verticalBasePoint_sub_one hv1, norm_div]
  have : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [this, le_div_iff₀ (norm_pos_iff.mpr hvm)]; linarith

lemma verticalDeckCoord_div_eq {x v : ℂ} (hx : x ≠ 0) (hvp : v + 1 ≠ 0) (hvm : v - 1 ≠ 0) (hD : 2 - x * (v - 1) ≠ 0) :
    -2 * (2 * (1 - (v + 1) / (v - 1))) / (x * (4 * ((v + 1) / (v - 1)))) /
      ((1 + x) * (-2 * (2 * (1 - (v + 1) / (v - 1))) / (x * (4 * ((v + 1) / (v - 1))))) - 1) =
    -2 / (-1 + x * v - 1 - x) := by
  have hy : -2 * (2 * (1 - (v + 1) / (v - 1))) / (x * (4 * ((v + 1) / (v - 1)))) = 2 / (x * (v + 1)) := by
    field_simp; ring
  have hxv : x * (v + 1) ≠ 0 := mul_ne_zero hx hvp
  have h2 : (1 + x) * (2 / (x * (v + 1))) - 1 = (2 - x * (v - 1)) / (x * (v + 1)) := by
    field_simp; ring
  rw [hy, h2, div_div_div_cancel_right₀ hxv]
  have h3 : -1 + x * v - 1 - x = -(2 - x * (v - 1)) := by ring
  rw [h3, div_neg, neg_div, neg_neg]

end MonopoleEquations.VerticalHoleBasePoint
