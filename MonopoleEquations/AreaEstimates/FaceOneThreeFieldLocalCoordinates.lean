import MonopoleEquations.AreaEstimates.GluingHypotheses
import MonopoleEquations.QuotientGluingModel.NormalizedGluingMaps
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.FaceOneThreeField
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

def faceOneThreeField (P : LengthIndependentData) (v : ℂ) : ℂ := (Real.exp (rampedDepthCorrection P.constants.initialDepth .horizontalNeg v) : ℝ) * conj (unitVector (cutoffOneSubAtThreePoints (conj v)⁻¹)) *
  exp ((P.twists.radialTwist (logNorm v) / 2 : ℝ) * I)

theorem fibreFactorHorizontalNeg_eq (P : LengthIndependentData) (j k : ℤ) (x : ℂ) : P.fibreFactorHorizontalNeg j k x = faceOneThreeField P (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k)) := rfl

theorem rampedDepthCorrection_horizontalNeg (a : ℝ) (w : ℂ) : rampedDepthCorrection a .horizontalNeg w = -smoothRamp a (2 * logNorm w) / 2 := by
  simp [rampedDepthCorrection, endDepth, isVertical]

theorem localCoordAtOne_conj (w : ℂ) : localCoordAtOne (conj w) = conj (localCoordAtOne w) := by
  simp [localCoordAtOne, map_div₀, map_ofNat]

theorem localCoordAtOne_inv (w : ℂ) (hw : w ≠ 0) : localCoordAtOne w⁻¹ = -localCoordAtOne w := by
  by_cases h : w + 1 = 0
  · have : w = -1 := by linear_combination h
    subst this; simp [localCoordAtOne]
  · have e1 : w⁻¹ - 1 = (1 - w) / w := by field_simp
    have e2 : w⁻¹ + 1 = (1 + w) / w := by field_simp
    have h' : 1 + w ≠ 0 := by rwa [add_comm]
    unfold localCoordAtOne
    rw [e1, e2]
    field_simp
    ring

theorem logNorm_conj (w : ℂ) : logNorm (conj w) = logNorm w := by simp [logNorm]

theorem unitVector_conj (w : ℂ) : unitVector (conj w) = conj (unitVector w) := by
  simp [unitVector, map_div₀]

theorem unitVector_mul_ofReal_of_pos (w : ℂ) (c : ℝ) (hc : 0 < c) : unitVector (w * c) = unitVector w := by
  unfold unitVector
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  push_cast
  have : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  by_cases hw : (‖w‖ : ℂ) = 0
  · simp [hw]
  · field_simp

theorem norm_twistCoordinate_sub_one_le (η : ℂ) (h : 1000 ≤ ‖η‖) : ‖twistCoordinate η - 1‖ ≤ 1 / 500 := by
  have h1 : 1999 ≤ ‖2 * η + 1‖ := by
    have := norm_sub_le (2 * η + 1) 1
    simp only [add_sub_cancel_right, norm_mul, norm_one] at this
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2] at this
    linarith
  have hne : 2 * η + 1 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at h1; linarith
  have e : twistCoordinate η - 1 = -2 / (2 * η + 1) := by
    unfold twistCoordinate; field_simp; ring
  rw [e, norm_div, norm_neg, div_le_iff₀ (by linarith)]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]; linarith

theorem faceOneThreeField_eq_unitVector_of_near_one (P : LengthIndependentData) (hs : 1 ≤ P.constants.initialDepth) (hpp : ∀ w : ℂ, ‖w - 1‖ ≤ cutoffRadius → cutoffOneSubAtThreePoints w = -localCoordAtOne w) (v : ℂ)
    (hv : ‖v - 1‖ ≤ 1 / 500) : faceOneThreeField P v = unitVector (localCoordAtOne v) := by
  have hn1 : 499 / 500 ≤ ‖v‖ := by
    have := norm_sub_norm_le (1 : ℂ) v
    rw [norm_sub_rev, norm_one] at this; linarith
  have hn2 : ‖v‖ ≤ 501 / 500 := by
    have := norm_sub_norm_le v 1
    rw [norm_one] at this; linarith
  have hv0 : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hn1; linarith
  have hlg : |logNorm v| ≤ 1 / 499 := by
    unfold logNorm; rw [abs_le]; constructor
    · have h3 := Real.one_sub_inv_le_log_of_pos (by linarith : 0 < ‖v‖)
      have h4 : ‖v‖⁻¹ ≤ 500 / 499 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
      linarith
    · have := Real.log_le_sub_one_of_pos (by linarith : 0 < ‖v‖); linarith
  have hbt : P.twists.radialTwist (logNorm v) = 0 := P.twists.radialTwist_eq_zero _ (by linarith)
  have hgam : rampedDepthCorrection P.constants.initialDepth .horizontalNeg v = 0 := by
    rw [rampedDepthCorrection_horizontalNeg]; unfold smoothRamp
    have h0 : smoothStep (2 * logNorm v - P.constants.initialDepth) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [(abs_le.1 hlg).2])
    rw [h0]; ring
  have hin : ‖(conj v)⁻¹ - 1‖ ≤ cutoffRadius := by
    have e : (conj v)⁻¹ - 1 = conj ((1 - v) / v) := by
      have hcv : conj v ≠ 0 := by simpa using hv0
      rw [map_div₀, map_sub, map_one]; field_simp
    rw [e, Complex.norm_conj, norm_div, norm_sub_rev, div_le_iff₀ (by linarith)]
    unfold cutoffRadius; nlinarith
  have hpp' : cutoffOneSubAtThreePoints (conj v)⁻¹ = conj (localCoordAtOne v) := by
    rw [hpp _ hin, localCoordAtOne_inv _ (by simpa using hv0), localCoordAtOne_conj, neg_neg]
  unfold faceOneThreeField; rw [hgam, hbt, hpp', unitVector_conj]; simp

theorem eventually_neg_lt_logNorm_localCoordAtOne (a : ℝ) (ha : 0 < a) (w₀ : ℂ) (h1 : w₀ ≠ 1) (h : -a < logNorm (localCoordAtOne w₀)) :
    ∀ᶠ w in 𝓝 w₀, -a < logNorm (localCoordAtOne w) := by
  by_cases hm : w₀ = -1
  · subst hm
    filter_upwards [ball_mem_nhds (-1 : ℂ) one_pos] with w hw
    rw [mem_ball, dist_eq_norm, sub_neg_eq_add] at hw
    by_cases hw1 : w + 1 = 0
    · simp [localCoordAtOne, hw1, logNorm]; linarith
    · have hpos : 0 < ‖w + 1‖ := norm_pos_iff.2 hw1
      have h2 : 1 < ‖w - 1‖ := by
        have := norm_sub_le (w + 1) (w - 1)
        have h3 : w + 1 - (w - 1) = 2 := by ring
        rw [h3] at this
        have h4 : ‖(2 : ℂ)‖ = 2 := by simp
        rw [h4] at this; linarith
      have h5 : 1 < ‖localCoordAtOne w‖ := by
        unfold localCoordAtOne
        rw [norm_div, norm_mul, lt_div_iff₀ hpos]
        have h4 : ‖(2 : ℂ)‖ = 2 := by simp
        rw [h4]; linarith
      unfold logNorm
      linarith [Real.log_pos h5]
  · have hne : w₀ + 1 ≠ 0 := fun h0 => hm (by linear_combination h0)
    have hX : localCoordAtOne w₀ ≠ 0 := by
      unfold localCoordAtOne
      exact div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.2 h1)) hne
    have hXc : ContinuousAt localCoordAtOne w₀ := by
      unfold localCoordAtOne
      exact ((continuous_const.mul (continuous_id.sub continuous_const)).continuousAt).div
        (continuous_id.add continuous_const).continuousAt hne
    have hc : ContinuousAt (fun w => logNorm (localCoordAtOne w)) w₀ := by
      unfold logNorm
      exact hXc.norm.log (by simpa using hX)
    exact hc.tendsto.eventually (lt_mem_nhds h)

theorem neg_lt_logNorm_localCoordAtOne_radialTwistMap (P : LengthIndependentData) (v : ℂ) (L : ℝ) (hL : 1 ≤ L) (h : -(6 / 5 * L) < logNorm (localCoordAtOne v)) :
    -(6 / 5 * L) < logNorm (localCoordAtOne (P.radialTwistMap 1 v)) ∧ (v ≠ 1 → P.radialTwistMap 1 v ≠ 1) := by
  unfold LengthIndependentData.radialTwistMap
  by_cases hs : |logNorm v| ≤ 1
  · rw [P.twists.radialTwist_eq_zero _ hs]
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
    exact ⟨h, id⟩
  · push Not at hs
    have hv0 : v ≠ 0 := by intro h0; simp [h0, logNorm] at hs; linarith
    set w := v * exp (((1 : ℝ) * P.twists.radialTwist (logNorm v) : ℝ) * I) with hwdef
    have hw : ‖w‖ = ‖v‖ := by
      rw [hwdef, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hr : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have e1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have e2 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    have hcase : 2 < ‖v‖ ∨ ‖v‖ < 1 / 2 := by
      unfold logNorm at hs
      rcases lt_abs.1 hs with h6 | h6
      · left
        have := (Real.lt_log_iff_exp_lt hr).1 h6; linarith
      · right
        have h7 : Real.log ‖v‖ < -1 := by linarith
        have := (Real.log_lt_iff_lt_exp hr).1 h7
        nlinarith [Real.exp_pos (-1)]
    have ha := abs_norm_sub_norm_le w 1
    have hb := norm_add_le w 1
    have hc := abs_norm_sub_norm_le w (-1)
    rw [norm_one, hw] at ha hb
    rw [norm_neg, norm_one, hw, sub_neg_eq_add] at hc
    have hpos : 0 < ‖w + 1‖ := by
      rcases hcase with h8 | h8
      · have := le_abs_self (‖v‖ - 1); linarith
      · have := neg_abs_le (‖v‖ - 1); linarith
    have key : 2 / 3 ≤ ‖localCoordAtOne w‖ := by
      unfold localCoordAtOne
      rw [norm_div, norm_mul, le_div_iff₀ hpos]
      have h4 : ‖(2 : ℂ)‖ = 2 := by simp
      rw [h4]
      rcases hcase with h8 | h8
      · have := le_abs_self (‖v‖ - 1); linarith
      · have := neg_abs_le (‖v‖ - 1); linarith
    constructor
    · unfold logNorm
      have h9 : Real.log (2 / 3) ≤ Real.log ‖localCoordAtOne w‖ := Real.log_le_log (by norm_num) key
      have h10 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
      norm_num at h10
      linarith
    · intro _ hw1
      have : ‖w‖ = 1 := by rw [hw1, norm_one]
      rw [hw] at this
      rcases hcase with h8 | h8 <;> linarith

theorem isSmoothNear_comp {f g : ℂ → ℂ} {z : ℂ} (hf : IsSmoothNear f (g z)) (hg : ContDiff ℝ ∞ g) : IsSmoothNear (f ∘ g) z := by
  have h1 : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ f (g y) := hg.continuous.continuousAt.tendsto.eventually hf
  filter_upwards [h1] with y hy
  exact hy.comp y hg.contDiffAt

theorem exists_local_log_of_isSmoothNear {E : ℂ → ℂ} {z : ℂ} (hE : IsSmoothNear E z) (h0 : E z ≠ 0) :
    ∃ ph : ℂ → ℂ, IsSmoothNear ph z ∧ (∀ᶠ y in 𝓝 z, exp (ph y) = E y) ∧
      ∀ᶠ y in 𝓝 z, fderiv ℝ ph y = (E y)⁻¹ • fderiv ℝ E y := by
  set c := E z with hc
  have hcont : ContinuousAt E z := hE.self_of_nhds.continuousAt
  have hsl : ∀ᶠ y in 𝓝 z, c⁻¹ * E y ∈ slitPlane := by
    have h1 : ContinuousAt (fun y => c⁻¹ * E y) z := continuousAt_const.mul hcont
    have h2 : c⁻¹ * E z = 1 := inv_mul_cancel₀ h0
    exact h1.eventually_mem (by rw [h2]; exact isOpen_slitPlane.mem_nhds one_mem_slitPlane)
  have hev := hE.and hsl
  refine ⟨fun y => log (c⁻¹ * E y) + log c, ?_, ?_, ?_⟩
  · filter_upwards [hev] with y ⟨hy1, hy2⟩
    have hl : ContDiffAt ℝ ∞ log (c⁻¹ * E y) := (contDiffAt_log hy2).restrict_scalars ℝ
    exact (hl.comp y (contDiffAt_const.mul hy1)).add contDiffAt_const
  · filter_upwards [hsl] with y hy
    rw [exp_add, exp_log (slitPlane_ne_zero hy), exp_log h0]; field_simp
  · filter_upwards [hev] with y ⟨hy1, hy2⟩
    have hd : HasFDerivAt E (fderiv ℝ E y) y := (hy1.differentiableAt (by simp)).hasFDerivAt
    have hd2 : HasFDerivAt (fun y => c⁻¹ • E y) (c⁻¹ • fderiv ℝ E y) y := hd.const_smul c⁻¹
    have hl := (((hasStrictDerivAt_log hy2).hasDerivAt.hasFDerivAt).restrictScalars ℝ).comp y hd2
    have hl2 := hl.add_const (log c)
    rw [show (fun y => log (c⁻¹ * E y) + log c) = (fun y => (log ∘ fun y => c⁻¹ • E y) y + log c) from rfl,
      hl2.fderiv]
    ext v
    simp
    field_simp

end MonopoleEquations.FaceOneThreeField
