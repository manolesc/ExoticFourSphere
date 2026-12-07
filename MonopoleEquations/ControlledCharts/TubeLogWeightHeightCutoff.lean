import MonopoleEquations.ControlledCharts.TubeLogWeightHeightNormalizedDomain
open Set Metric Filter FourManifoldQuotient Complex
open scoped ComplexConjugate
noncomputable section
namespace MonopoleEquations.TubeLogWeightHeight
open MonopoleEquations.BubbleGluing

theorem abs_logNorm_cutoffOneSub_le (g : GluingData) (hpp : g.CutoffProfileProperties) (w : ℂ) (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    |logNorm (cutoffOneSubAtThreePoints w) - logNorm (1 - w)| ≤ Real.log 2 := by
  obtain ⟨a, b⟩ := hpp.norm_cutoffOneSub_comparable w hw0
  have p1 : 0 < ‖1 - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hw1))
  have p2 : 0 < ‖cutoffOneSubAtThreePoints w‖ := by linarith
  have u1 : Real.log (‖1 - w‖ / 2) ≤ Real.log ‖cutoffOneSubAtThreePoints w‖ := Real.log_le_log (by positivity) a
  have u2 : Real.log ‖cutoffOneSubAtThreePoints w‖ ≤ Real.log (2 * ‖1 - w‖) := Real.log_le_log p2 b
  rw [Real.log_div p1.ne' (by norm_num)] at u1
  rw [Real.log_mul (by norm_num) p1.ne'] at u2
  unfold logNorm; rw [abs_le]; constructor <;> linarith

theorem cutoffOneSub_ne_zero (g : GluingData) (hpp : g.CutoffProfileProperties) (w : ℂ) (hw0 : w ≠ 0) (hw1 : w ≠ 1) : cutoffOneSubAtThreePoints w ≠ 0 := by
  obtain ⟨a, -⟩ := hpp.norm_cutoffOneSub_comparable w hw0
  have p1 : 0 < ‖1 - w‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hw1))
  intro h; rw [h, norm_zero] at a; linarith

theorem log_two_lt_seven_tenths : Real.log 2 < 7 / 10 := by
  have := Real.log_two_lt_d9; linarith

theorem tubeLogWeight_eq_height_of_mem_horizontalDeck (g : GluingData) (hpp : g.CutoffProfileProperties) (c : ConstantChoice) (hs : 0 ≤ c.initialDepth) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalDeck) :
    |logNorm p.1 - heightOverBoundary g.depth .horizontalDeck (tubeLogWeight c.initialDepth .horizontalDeck (g.fromNormalized .horizontalDeck p)) (fun j => c.neighbourDepth .horizontalDeck j (g.fromNormalized .horizontalDeck p).2)|
      ≤ 2 * c.initialDepth + 6 := by
  have h1 := fst_ne_zero_of_mem_normalizedTubeDomain g .horizontalDeck p hp
  have hw0 : p.2 ≠ 0 := hp.1
  have hw1 : p.2 ≠ 1 := hp.2.1
  have hpn := cutoffOneSub_ne_zero g hpp p.2 hw0 hw1
  have e1 : logNorm (g.fromNormalized .horizontalDeck p).1 = logNorm p.1 + 3 * -g.depth - logNorm (cutoffOneSubAtThreePoints p.2) := by
    simp only [GluingData.fromNormalized, GluingData.expNegDepth]
    unfold logNorm
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.log_div (by positivity) (norm_ne_zero_iff.2 hpn),
      Real.log_mul (norm_ne_zero_iff.2 h1) (by positivity), Real.log_pow, Real.log_exp]
    push_cast; ring
  have e2 : (g.fromNormalized .horizontalDeck p).2 = p.2 := rfl
  simp [heightOverBoundary, tubeLogWeight, rampedDepthCorrection, ConstantChoice.neighbourDepth, endDepth, isVertical, faceMultiplicity, e1, e2]
  have a1 := abs_logNorm_cutoffOneSub_le g hpp p.2 hw0 hw1
  have a2 := abs_logNorm_one_sub_add_localCoordAtOne_le_log_two p.2
  have a3 := abs_smoothRamp_sub_max_le_add_one hs (2 * logNorm p.2)
  rw [max_two_mul_zero] at a3
  have a4 := abs_smoothRamp_sub_max_le_add_one hs (-logNorm (localCoordAtOne p.2))
  have a5 := log_two_lt_seven_tenths
  rw [abs_le] at *
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

theorem norm_mul_exp_neg_ofReal_mul_I (w : ℂ) (x : ℝ) : ‖w * exp (-(x : ℂ) * I)‖ = ‖w‖ := by
  rw [norm_mul, show -(x : ℂ) * I = ((-x : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
    mul_one]

theorem tubeLogWeight_eq_height_of_mem_horizontalNeg (g : GluingData) (hpp : g.CutoffProfileProperties) (c : ConstantChoice) (hs : 0 ≤ c.initialDepth) (p : ComplexTwoSpace) (hp : p ∈ g.normalizedTubeDomain .horizontalNeg) :
    |logNorm p.1 - heightOverBoundary g.depth .horizontalNeg (tubeLogWeight c.initialDepth .horizontalNeg (g.fromNormalized .horizontalNeg p)) (fun j => c.neighbourDepth .horizontalNeg j (g.fromNormalized .horizontalNeg p).2)|
      ≤ 2 * c.initialDepth + 6 := by
  have h1 := fst_ne_zero_of_mem_normalizedTubeDomain g .horizontalNeg p hp
  have hw0 : p.2 ≠ 0 := hp.1
  have hw1 : p.2 ≠ 1 := hp.2.1
  have hi0 : p.2⁻¹ ≠ 0 := inv_ne_zero hw0
  have hi1 : p.2⁻¹ ≠ 1 := by intro h; apply hw1; rw [← inv_inv p.2, h, inv_one]
  have hpn := cutoffOneSub_ne_zero g hpp p.2⁻¹ hi0 hi1
  have e1 : logNorm (g.fromNormalized .horizontalNeg p).1 = logNorm p.1 + -g.depth + logNorm (cutoffOneSubAtThreePoints p.2⁻¹) := by
    simp only [GluingData.fromNormalized, GluingData.expNegDepth]
    unfold logNorm
    rw [show -((g.twists.radialTwist (Real.log ‖p.2‖) / 2 : ℝ) : ℂ) * I =
        ((-(g.twists.radialTwist (Real.log ‖p.2‖) / 2) : ℝ) : ℂ) * I by push_cast; ring]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      Real.log_mul (by positivity) (norm_ne_zero_iff.2 hpn),
      Real.log_mul (norm_ne_zero_iff.2 h1) (by positivity), Real.log_exp]
  have e2 : logNorm (g.fromNormalized .horizontalNeg p).2 = logNorm p.2 := by
    unfold logNorm; simp only [GluingData.fromNormalized]; rw [norm_mul_exp_neg_ofReal_mul_I]
  have a7 : |logNorm (1 - (g.fromNormalized .horizontalNeg p).2) - logNorm (1 - p.2)| ≤ 2 * Real.log 2 := by
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    by_cases hA : |logNorm p.2| ≤ 1
    · have hb : g.twists.radialTwist (logNorm p.2) = 0 := g.twists.radialTwist_eq_zero _ hA
      have : (g.fromNormalized .horizontalNeg p).2 = p.2 := by simp only [GluingData.fromNormalized]; rw [hb]; simp
      rw [this, sub_self, abs_zero]; positivity
    · replace hA := not_le.1 hA
      have f1 := abs_logNorm_one_sub_sub_max_le_log_two p.2 hA.le
      have f2 := abs_logNorm_one_sub_sub_max_le_log_two (g.fromNormalized .horizontalNeg p).2 (by rw [e2]; exact hA.le)
      rw [e2] at f2
      rw [abs_le] at *; constructor <;> linarith [f1.1, f1.2, f2.1, f2.2]
  have a1 := abs_logNorm_cutoffOneSub_le g hpp p.2⁻¹ hi0 hi1
  have a1' : logNorm (1 - p.2⁻¹) = logNorm (1 - p.2) - logNorm p.2 := by
    have : 1 - p.2⁻¹ = -(1 - p.2) / p.2 := by field_simp; ring
    unfold logNorm
    rw [this, norm_div, norm_neg, Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 (Ne.symm hw1)))
      (norm_ne_zero_iff.2 hw0)]
  have a2 := abs_logNorm_one_sub_add_localCoordAtOne_le_log_two (g.fromNormalized .horizontalNeg p).2
  rw [e2] at a2
  have a3 := abs_smoothRamp_sub_max_le_add_one hs (-(2 * logNorm p.2))
  have a3' : max (-(2 * logNorm p.2)) 0 = 2 * max (-logNorm p.2) 0 := by
    rw [show -(2 * logNorm p.2) = 2 * (-logNorm p.2) by ring, max_two_mul_zero]
  have a4 := abs_smoothRamp_sub_max_le_add_one hs (-logNorm (localCoordAtOne (g.fromNormalized .horizontalNeg p).2))
  have a6 : max (logNorm p.2) 0 - max (-logNorm p.2) 0 = logNorm p.2 := by
    rcases le_total (logNorm p.2) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have a5 := log_two_lt_seven_tenths
  simp [heightOverBoundary, tubeLogWeight, rampedDepthCorrection, ConstantChoice.neighbourDepth, endDepth, isVertical, faceMultiplicity, cornerInTriangle, Fin.sum_univ_three, e1, e2]
  rw [abs_le] at *
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a7.1, a7.2]

end MonopoleEquations.TubeLogWeightHeight
