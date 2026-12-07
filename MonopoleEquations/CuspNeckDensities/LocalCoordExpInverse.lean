import MonopoleEquations.CuspNeckDensities.NeckRescalingAndLattice
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.LocalCoordExpInverse
open MonopoleEquations.SurfaceDegenerationHypotheses

lemma exp_add_one_ne_zero_of_abs_im_lt_pi {z : ℂ} (hz : |z.im| < π) : exp z + 1 ≠ 0 := by
  intro h
  have h1 : exp z = -1 := by linear_combination h
  have h2 : log (exp z) = z := log_exp (by linarith [(abs_lt.1 hz).1]) (by linarith [(abs_lt.1 hz).2])
  rw [h1, log_neg_one] at h2
  have : z.im = π := by rw [← h2]; simp
  rw [this, abs_of_pos Real.pi_pos] at hz
  exact lt_irrefl _ hz

lemma abs_im_lt_pi_of_norm_lt_three {z : ℂ} (hz : ‖z‖ < 3) : |z.im| < π :=
  lt_of_le_of_lt (abs_im_le_norm z) (lt_trans hz Real.pi_gt_three)

lemma localCoordAtOne_eq (w : ℂ) : localCoordAtOne w = 2 * (w - 1) / (w + 1) := rfl

lemma re_two_add_div_two_sub_pos {ζ : ℂ} (h : ‖ζ‖ < 2) : 0 < ((2 + ζ) / (2 - ζ)).re := by
  have hn : ζ.re ^ 2 + ζ.im ^ 2 < 4 := by
    have := Complex.sq_norm ζ; rw [normSq_apply] at this; nlinarith [norm_nonneg ζ]
  have h2 : (2 - ζ) ≠ 0 := by
    intro e; have : ζ = 2 := by linear_combination -e
    rw [this] at h; norm_num at h
  have hp : 0 < normSq (2 - ζ) := normSq_pos.2 h2
  rw [div_re]
  simp only [add_re, sub_re, add_im, sub_im, re_ofNat, im_ofNat]
  rw [← add_div]
  apply div_pos _ hp
  nlinarith

lemma two_add_ne_zero_of_norm_lt_two {ζ : ℂ} (h : ‖ζ‖ < 2) : 2 + ζ ≠ 0 := by
  intro e; have : ζ = -2 := by linear_combination e
  rw [this] at h; norm_num at h

lemma two_sub_ne_zero_of_norm_lt_two {ζ : ℂ} (h : ‖ζ‖ < 2) : 2 - ζ ≠ 0 := by
  intro e; have : ζ = 2 := by linear_combination -e
  rw [this] at h; norm_num at h

lemma two_add_div_two_sub_mem_slitPlane {ζ : ℂ} (h : ‖ζ‖ < 2) : (2 + ζ) / (2 - ζ) ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inl (re_two_add_div_two_sub_pos h))

lemma arg_two_add_div_two_sub_ne_pi {ζ : ℂ} (h : ‖ζ‖ < 2) : ((2 + ζ) / (2 - ζ)).arg ≠ π := by
  intro e
  have := abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_two_add_div_two_sub_pos h))
  rw [e, abs_of_pos Real.pi_pos] at this
  linarith [Real.pi_pos]

lemma twoArtanhHalf_localCoordAtOne_exp (z : ℂ) (hz : ‖z‖ < 3) : twoArtanhHalf (localCoordAtOne (exp z)) = z := by
  have h1 := exp_add_one_ne_zero_of_abs_im_lt_pi (abs_im_lt_pi_of_norm_lt_three hz)
  have hi := abs_im_lt_pi_of_norm_lt_three hz
  have e : (2 + localCoordAtOne (exp z)) / (2 - localCoordAtOne (exp z)) = exp z := by
    rw [localCoordAtOne_eq]
    have h3 : 2 - 2 * (exp z - 1) / (exp z + 1) = 4 / (exp z + 1) := by field_simp; ring
    rw [h3]; field_simp; ring
  unfold twoArtanhHalf; rw [e]
  exact log_exp (by linarith [(abs_lt.1 hi).1]) (by linarith [(abs_lt.1 hi).2])

lemma hasDerivAt_localCoordAtOne_exp {z : ℂ} (h1 : exp z + 1 ≠ 0) :
    HasDerivAt (fun y => localCoordAtOne (exp y)) (4 * exp z / (exp z + 1) ^ 2) z := by
  have ha : HasDerivAt (fun y => 2 * (exp y - 1)) (2 * exp z) z := by
    simpa using ((hasDerivAt_exp z).sub_const 1).const_mul 2
  have hb : HasDerivAt (fun y => exp y + 1) (exp z) z := (hasDerivAt_exp z).add_const 1
  have := ha.div hb h1
  rw [show 4 * exp z / (exp z + 1) ^ 2 = (2 * exp z * (exp z + 1) - 2 * (exp z - 1) * exp z) / (exp z + 1) ^ 2 by
    ring]
  exact this

lemma analyticAt_localCoordAtOne_exp_and_deriv_ne_zero (z : ℂ) (hz : ‖z‖ < 3) : AnalyticAt ℂ (fun y => localCoordAtOne (exp y)) z ∧
    deriv (fun y => localCoordAtOne (exp y)) z ≠ 0 := by
  have h1 := exp_add_one_ne_zero_of_abs_im_lt_pi (abs_im_lt_pi_of_norm_lt_three hz)
  refine ⟨?_, ?_⟩
  · simp only [localCoordAtOne_eq]
    exact ((analyticAt_const.mul (analyticAt_cexp.sub analyticAt_const))).div
      (analyticAt_cexp.add analyticAt_const) h1
  · rw [(hasDerivAt_localCoordAtOne_exp h1).deriv]
    exact div_ne_zero (mul_ne_zero (by norm_num) (exp_ne_zero z)) (pow_ne_zero 2 h1)

lemma localCoordAtOne_exp_twoArtanhHalf (ζ : ℂ) (h : ‖ζ‖ < 2) : localCoordAtOne (exp (twoArtanhHalf ζ)) = ζ := by
  have ha := two_add_ne_zero_of_norm_lt_two h; have hs := two_sub_ne_zero_of_norm_lt_two h
  unfold twoArtanhHalf; rw [exp_log (div_ne_zero ha hs), localCoordAtOne_eq]
  have h3 : (2 + ζ) / (2 - ζ) + 1 = 4 / (2 - ζ) := by field_simp; ring
  rw [h3]; field_simp; ring

lemma hasDerivAt_twoArtanhHalf {ζ : ℂ} (h : ‖ζ‖ < 2) : HasDerivAt twoArtanhHalf (4 / (4 - ζ ^ 2)) ζ := by
  have ha := two_add_ne_zero_of_norm_lt_two h; have hs := two_sub_ne_zero_of_norm_lt_two h
  have hd : HasDerivAt (fun y : ℂ => (2 + y) / (2 - y)) (4 / (2 - ζ) ^ 2) ζ := by
    have := ((hasDerivAt_id ζ).const_add 2).div ((hasDerivAt_id ζ).const_sub 2) hs
    simp only [id] at this
    rw [show (4 : ℂ) / (2 - ζ) ^ 2 = (1 * (2 - ζ) - (2 + ζ) * -1) / (2 - ζ) ^ 2 by ring]
    exact this
  have := hd.clog (two_add_div_two_sub_mem_slitPlane h)
  unfold twoArtanhHalf
  convert this using 1
  have h4 : (4 : ℂ) - ζ ^ 2 = (2 + ζ) * (2 - ζ) := by ring
  rw [h4]; field_simp

lemma analyticAt_twoArtanhHalf_and_deriv_eq (ζ : ℂ) (h : ‖ζ‖ < 2) : AnalyticAt ℂ twoArtanhHalf ζ ∧ deriv twoArtanhHalf ζ = 4 / (4 - ζ ^ 2) := by
  have hs := two_sub_ne_zero_of_norm_lt_two h
  refine ⟨?_, (hasDerivAt_twoArtanhHalf h).deriv⟩
  unfold twoArtanhHalf
  exact AnalyticAt.clog ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) hs)
    (two_add_div_two_sub_mem_slitPlane h)

lemma localCoordAtOne_exp_neg (z : ℂ) : localCoordAtOne (exp (-z)) = -localCoordAtOne (exp z) := by
  rw [exp_neg, localCoordAtOne_eq, localCoordAtOne_eq]
  have hw := exp_ne_zero z
  by_cases h : exp z + 1 = 0
  · have : exp z = -1 := by linear_combination h
    rw [this]; norm_num
  · have h2 : (exp z)⁻¹ + 1 ≠ 0 := by
      rw [show (exp z)⁻¹ + 1 = (exp z + 1) / exp z by field_simp; ring]
      exact div_ne_zero h hw
    rw [eq_neg_iff_add_eq_zero, div_add_div _ _ h2 h, div_eq_zero_iff]
    left
    have := inv_mul_cancel₀ hw
    linear_combination 4 * this

lemma localCoordAtOne_exp_conj (z : ℂ) : localCoordAtOne (exp (conj z)) = conj (localCoordAtOne (exp z)) := by
  have c2 : (starRingEnd ℂ) (2:ℂ) = 2 := map_ofNat _ 2
  rw [exp_conj, localCoordAtOne_eq, localCoordAtOne_eq]; simp [map_div₀, c2]

lemma twoArtanhHalf_neg (ζ : ℂ) (h : ‖ζ‖ < 2) : twoArtanhHalf (-ζ) = -twoArtanhHalf ζ := by
  unfold twoArtanhHalf
  rw [show (2 + -ζ) / (2 - -ζ) = ((2 + ζ) / (2 - ζ))⁻¹ by rw [inv_div]; ring_nf]
  exact log_inv _ (arg_two_add_div_two_sub_ne_pi h)

lemma twoArtanhHalf_conj (ζ : ℂ) (h : ‖ζ‖ < 2) : twoArtanhHalf (conj ζ) = conj (twoArtanhHalf ζ) := by
  unfold twoArtanhHalf
  rw [show (2 + conj ζ) / (2 - conj ζ) = conj ((2 + ζ) / (2 - ζ)) by
    have c2 : (starRingEnd ℂ) (2:ℂ) = 2 := map_ofNat _ 2
    simp [map_div₀, c2]]
  exact log_conj _ (arg_two_add_div_two_sub_ne_pi h)

lemma re_pos_iff_re_twoArtanhHalf_pos (ζ : ℂ) (h : ‖ζ‖ < 2) : 0 < ζ.re ↔ 0 < (twoArtanhHalf ζ).re := by
  have ha := two_add_ne_zero_of_norm_lt_two h; have hs := two_sub_ne_zero_of_norm_lt_two h
  unfold twoArtanhHalf
  rw [log_re, norm_div, Real.log_pos_iff (by positivity), one_lt_div (norm_pos_iff.2 hs)]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply]
  simp only [add_re, sub_re, add_im, sub_im, re_ofNat, im_ofNat]
  constructor <;> intro <;> nlinarith

end MonopoleEquations.LocalCoordExpInverse
