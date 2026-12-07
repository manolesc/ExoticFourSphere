import MonopoleEquations.QuotientGluingModel.HorizontalLogNormBounds
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeStripMembership
open MonopoleEquations.BubbleGluing

lemma norm_exp_neg_ofReal_mul_I (r : ℝ) : ‖Complex.exp (-(r : ℂ) * I)‖ = 1 := by
  rw [← Complex.ofReal_neg]; exact Complex.norm_exp_ofReal_mul_I _

lemma relativeNormalSize_fromNormalized_horizontalNeg (g : GluingData) (p : ComplexTwoSpace) :
    relativeNormalSize g.params .horizontalNeg (g.fromNormalized .horizontalNeg p) = ‖p.1‖ * g.expNegDepth * ‖cutoffOneSubAtThreePoints p.2⁻¹‖ * max 1 ‖p.2‖ := by
  simp only [relativeNormalSize, GluingData.fromNormalized, norm_mul, norm_exp_neg_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (expNegDepth_pos g), mul_one]

lemma le_logNorm_or_logNorm_le_of_horizontalNeg (g : GluingData) (hP : g.CutoffProfileProperties) (p : ComplexTwoSpace) (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0)
    (hρ : logNorm p.1 ≤ g.depth / 20) (hrel : Real.exp (-g.depth / 100) ≤ relativeNormalSize g.params .horizontalNeg (g.fromNormalized .horizontalNeg p)) :
    9 / 10 * g.depth ≤ logNorm p.2 ∨ logNorm p.2 ≤ -(9 / 10) * g.depth := by
  have hL := depth_pos g hP
  have hL' := hP.depth_ge
  rw [relativeNormalSize_fromNormalized_horizontalNeg] at hrel
  set w := p.2 with hw
  have hwpos : 0 < ‖w‖ := norm_pos_iff.2 h2
  have hPs := (hP.norm_cutoffOneSub_comparable w⁻¹ (inv_ne_zero h2)).2
  have ha := norm_le_exp_of_logNorm_le p.1 _ h1 hρ
  have hq : g.expNegDepth = Real.exp (-g.depth) := rfl
  have h4 : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
  have hinv : ‖1 - w⁻¹‖ ≤ 1 + ‖w‖⁻¹ := by
    calc ‖1 - w⁻¹‖ ≤ ‖(1 : ℂ)‖ + ‖w⁻¹‖ := norm_sub_le _ _
      _ = 1 + ‖w‖⁻¹ := by simp
  have hb : Real.exp (-g.depth / 100) ≤
      Real.exp (g.depth / 20) * Real.exp (-g.depth) * (2 * (1 + ‖w‖⁻¹)) * max 1 ‖w‖ := by
    refine hrel.trans ?_
    have : ‖cutoffOneSubAtThreePoints w⁻¹‖ ≤ 2 * (1 + ‖w‖⁻¹) := hPs.trans (by linarith)
    rw [← hq]
    have hM : 0 ≤ max 1 ‖w‖ := le_trans zero_le_one (le_max_left _ _)
    have := expNegDepth_pos g
    gcongr
  rw [← Real.exp_add] at hb
  rcases le_total 1 ‖w‖ with hw1 | hw1
  · left
    rw [max_eq_right hw1] at hb
    have hi : ‖w‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hw1
    have hb2 : Real.exp (-g.depth / 100) ≤ Real.exp (g.depth / 20 + -g.depth) * 4 * ‖w‖ := by
      refine hb.trans ?_
      have := Real.exp_pos (g.depth / 20 + -g.depth)
      gcongr; linarith
    have hpos : 0 < Real.exp (g.depth / 20 + -g.depth) * 4 * ‖w‖ := by positivity
    have hl := (Real.le_log_iff_exp_le hpos).2 hb2
    rw [Real.log_mul (by positivity) hwpos.ne', Real.log_mul (Real.exp_pos _).ne' (by norm_num),
      Real.log_exp] at hl
    have : logNorm w = Real.log ‖w‖ := rfl
    nlinarith
  · right
    rw [max_eq_left hw1, mul_one] at hb
    have hi : 1 ≤ ‖w‖⁻¹ := one_le_inv_iff₀.2 ⟨hwpos, hw1⟩
    have hb2 : Real.exp (-g.depth / 100) ≤ Real.exp (g.depth / 20 + -g.depth) * 4 * ‖w‖⁻¹ := by
      refine hb.trans ?_
      have := Real.exp_pos (g.depth / 20 + -g.depth)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) this.le
    have hpos : 0 < Real.exp (g.depth / 20 + -g.depth) * 4 * ‖w‖⁻¹ := by positivity
    have hl := (Real.le_log_iff_exp_le hpos).2 hb2
    rw [Real.log_mul (by positivity) (inv_pos.2 hwpos).ne', Real.log_mul (Real.exp_pos _).ne' (by norm_num),
      Real.log_exp, Real.log_inv] at hl
    have : logNorm w = Real.log ‖w‖ := rfl
    nlinarith

end MonopoleEquations.TubeStripMembership
