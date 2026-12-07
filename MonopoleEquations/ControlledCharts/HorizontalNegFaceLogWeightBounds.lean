import MonopoleEquations.ControlledCharts.HorizontalFaceLogWeightBounds
open Set Metric Filter FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DepthFaceBounds
open MonopoleEquations.BubbleGluing

theorem norm_cutoffOneSub_bounds (g : GluingData) (hP : g.CutoffProfileProperties) (w : ℂ) (h0 : w ≠ 0) (h1 : w ≠ 1) :
    |logNorm (cutoffOneSubAtThreePoints w⁻¹) - (logNorm (w - 1) - logNorm w)| ≤ Real.log 2 := by
  have hs := hP.norm_cutoffOneSub_comparable w⁻¹ (inv_ne_zero h0)
  have hw : 0 < ‖w‖ := norm_pos_iff.2 h0
  have hw1 : 0 < ‖w - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 h1)
  have ht : ‖1 - w⁻¹‖ = ‖w - 1‖ / ‖w‖ := by
    rw [← norm_div]; congr 1; field_simp
  rw [ht] at hs
  have htp : 0 < ‖w - 1‖ / ‖w‖ := div_pos hw1 hw
  have hlt : logNorm (w - 1) - logNorm w = Real.log (‖w - 1‖ / ‖w‖) := by
    unfold logNorm; rw [Real.log_div hw1.ne' hw.ne']
  rw [hlt]
  have hpp : 0 < ‖cutoffOneSubAtThreePoints w⁻¹‖ := by linarith [hs.1, half_pos htp]
  have u1 : Real.log ‖cutoffOneSubAtThreePoints w⁻¹‖ ≤ Real.log 2 + Real.log (‖w - 1‖ / ‖w‖) := by
    rw [← Real.log_mul (by norm_num) htp.ne']; exact Real.log_le_log hpp hs.2
  have u2 : Real.log (‖w - 1‖ / ‖w‖) - Real.log 2 ≤ Real.log ‖cutoffOneSubAtThreePoints w⁻¹‖ := by
    rw [← Real.log_div htp.ne' (by norm_num)]; exact Real.log_le_log (by positivity) hs.1
  unfold logNorm; rw [abs_le]; constructor <;> linarith

theorem two_mul_add_max_neg_sub_two_mul_max_eq_zero (y : ℝ) : 2 * y + max (-(2 * y)) 0 - 2 * max y 0 = 0 := by
  rcases le_total y 0 with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

theorem max_sub_self_eq_max_neg (y : ℝ) : max y 0 - y = max (-y) 0 := by
  rcases le_total y 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

theorem tubeLogWeight_bounds_horizontalNeg (g : GluingData) (hP : g.CutoffProfileProperties) (c : ConstantChoice) (p : ComplexTwoSpace) (hS : p ∈ g.tubeStrip .horizontalNeg 50) :
    (g.fromNormalized .horizontalNeg p).1 ≠ 0 ∧ (g.fromNormalized .horizontalNeg p).2 ≠ 0 ∧ (g.fromNormalized .horizontalNeg p).2 ≠ 1 ∧
    (∀ a, g.depth / 10 - 3 ≤ tubeLogWeight a .horizontalNeg (g.fromNormalized .horizontalNeg p)) ∧
    |2 * tubeLogWeight c.initialDepth .horizontalNeg (g.fromNormalized .horizontalNeg p) + c.triangularEndDepthSum .horizontalNeg (g.fromNormalized .horizontalNeg p).2 - 2 * g.depth + 2 * faceMultiplicity .horizontalNeg * logNorm p.1 -
      2 * c.neighbourDepth .horizontalNeg 2 (g.fromNormalized .horizontalNeg p).2| ≤ 3 * |c.initialDepth| + 20 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hS
  have hL : 0 < g.depth := by linarith [hP.depth_ge]
  have e0 := (h6 0).1
  have e1 := (h6 1).1
  have hr0 : 0 < g.heightUnit := by unfold GluingData.heightUnit; linarith
  have hLr : g.depth = 1000 * g.heightUnit := by unfold GluingData.heightUnit; ring
  have hlr : ∀ z, logNorm z = g.scaledLogNorm z * g.heightUnit := fun z => by unfold GluingData.scaledLogNorm; field_simp
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have hppne : cutoffOneSubAtThreePoints p.2⁻¹ ≠ 0 := hP.cutoffOneSub_ne_zero _ (inv_ne_zero h2) (fun h => h3 (inv_eq_one.1 h))
  have hn1 : ‖(g.fromNormalized .horizontalNeg p).1‖ = ‖p.1‖ * Real.exp (-g.depth) * ‖cutoffOneSubAtThreePoints p.2⁻¹‖ := by
    simp only [GluingData.fromNormalized, GluingData.expNegDepth]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    simp
  have hn2 : ‖(g.fromNormalized .horizontalNeg p).2‖ = ‖p.2‖ := by
    simp only [GluingData.fromNormalized]
    rw [norm_mul, Complex.norm_exp]
    simp
  have hn3 : |logNorm p.2| ≤ 1 → (g.fromNormalized .horizontalNeg p).2 = p.2 := by
    intro h
    simp only [GluingData.fromNormalized]
    rw [g.twists.radialTwist_eq_zero _ h]
    simp
  have hp1 : 0 < ‖p.1‖ := norm_pos_iff.2 h1
  have hp2 : 0 < ‖p.2‖ := norm_pos_iff.2 h2
  have hpp : 0 < ‖cutoffOneSubAtThreePoints p.2⁻¹‖ := norm_pos_iff.2 hppne
  have hlg1 : logNorm (g.fromNormalized .horizontalNeg p).1 = logNorm p.1 - g.depth + logNorm (cutoffOneSubAtThreePoints p.2⁻¹) := by
    unfold logNorm
    rw [hn1, Real.log_mul (by positivity) hpp.ne', Real.log_mul hp1.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hlg2 : logNorm (g.fromNormalized .horizontalNeg p).2 = logNorm p.2 := by unfold logNorm; rw [hn2]
  have hraw : ∀ a, tubeLogWeight a .horizontalNeg (g.fromNormalized .horizontalNeg p) =
      -(logNorm (g.fromNormalized .horizontalNeg p).1) + -smoothRamp a (2 * logNorm (g.fromNormalized .horizontalNeg p).2) / 2 := by
    intro a; simp [tubeLogWeight, rampedDepthCorrection, faceMultiplicity, isVertical, endDepth]
  have hlt : c.triangularEndDepthSum .horizontalNeg (g.fromNormalized .horizontalNeg p).2 =
      smoothRamp c.initialDepth (-(2 * logNorm (g.fromNormalized .horizontalNeg p).2)) + smoothRamp c.initialDepth (2 * logNorm (g.fromNormalized .horizontalNeg p).2) := by
    simp [ConstantChoice.triangularEndDepthSum, ConstantChoice.neighbourDepth, cornerInTriangle, endDepth, isVertical, Fin.sum_univ_three]
  have hlb : c.neighbourDepth .horizontalNeg 2 (g.fromNormalized .horizontalNeg p).2 = smoothRamp c.initialDepth (-logNorm (localCoordAtOne (g.fromNormalized .horizontalNeg p).2)) := by
    simp [ConstantChoice.neighbourDepth, endDepth, isVertical]
  have hmD : faceMultiplicity .horizontalNeg = 1 := by simp [faceMultiplicity, isVertical]
  have e0' : -1 < 3 * (g.scaledLogNorm p.2 + 1000 / 3) / 4 + g.scaledLogNorm p.1 / 4 := by simpa [neighborLogRadius, GluingData.neighborOffset] using e0
  have e1' : -1 < 3 * (1000 / 3 - g.scaledLogNorm p.2) / 4 + g.scaledLogNorm p.1 / 4 := by simpa [neighborLogRadius, GluingData.neighborOffset] using e1
  have a1 := norm_cutoffOneSub_bounds g hP p.2 h2 h3
  have a0 := logNorm_sub_one_le p.2
  have hPle : logNorm (cutoffOneSubAtThreePoints p.2⁻¹) ≤ 2 + max (-logNorm p.2) 0 := by
    have := max_sub_self_eq_max_neg (logNorm p.2)
    rw [abs_le] at a1
    linarith [a1.2]
  refine ⟨?_, ?_, ?_, fun a => ?_, ?_⟩
  · intro h; have := hn1; rw [h, norm_zero] at this
    have : 0 < ‖p.1‖ * Real.exp (-g.depth) * ‖cutoffOneSubAtThreePoints p.2⁻¹‖ := by positivity
    linarith
  · intro h; have := hn2; rw [h, norm_zero] at this; linarith
  · intro h
    by_cases hA : |logNorm p.2| ≤ 1
    · exact h3 ((hn3 hA).symm.trans h)
    · have := hn2; rw [h, norm_one] at this
      have : logNorm p.2 = 0 := by unfold logNorm; rw [← this, Real.log_one]
      rw [this, abs_zero] at hA; exact hA zero_le_one
  · rw [hraw, hlg1, hlg2, hLr, hlr p.1, hlr p.2]
    rw [hlr p.2] at hPle
    have := horizontal_depth_lower_bound_with_shift (s := a) hr0 h4 h5 e0' e1' hPle
    linarith
  · rw [hraw, hlt, hlb, hlg1, hlg2, hmD]
    have a2 := abs_smoothRamp_sub_max_le c.initialDepth (-(2 * logNorm p.2))
    have a3 := abs_smoothRamp_sub_max_le c.initialDepth (-logNorm (localCoordAtOne (g.fromNormalized .horizontalNeg p).2))
    have a4 := bound_of_norm_eq_of_abs_logNorm_le_one p.2 (g.fromNormalized .horizontalNeg p).2 h2 h3 hn2 hn3
    have a5 := two_mul_add_max_neg_sub_two_mul_max_eq_zero (logNorm p.2)
    have a6 := abs_nonneg c.initialDepth
    rw [abs_le] at a1 a2 a3 a4 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]

end MonopoleEquations.DepthFaceBounds
