import MonopoleEquations.QuotientGluingModel.FromNormalizedGluingFormulas
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient Filter
noncomputable section
namespace MonopoleEquations.FaceFoldingNormalization
open MonopoleEquations.BubbleGluing

variable (g : GluingData)

theorem fromNormalized_horizontalNeg_of_near_one (hP : g.CutoffProfileProperties) (p : ComplexTwoSpace) (h : ‖p.2 - 1‖ ≤ cutoffRadius / 2) :
    g.fromNormalized .horizontalNeg p = (p.1 * g.expNegDepth * localCoordAtOne p.2, p.2) := by
  have he : cutoffRadius = 1 / 100 := rfl
  rw [he] at h
  have hn1 : 1 - ‖p.2‖ ≤ ‖p.2 - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) p.2; rw [norm_one, norm_sub_rev] at this; exact this
  have hn2 : ‖p.2‖ - 1 ≤ ‖p.2 - 1‖ := by
    have := norm_sub_norm_le p.2 (1 : ℂ); rwa [norm_one] at this
  have hpos : 0 < ‖p.2‖ := by linarith
  have hw0 : p.2 ≠ 0 := norm_pos_iff.mp hpos
  have hl1 : Real.log ‖p.2‖ ≤ 1 := by
    have := Real.log_le_sub_one_of_pos hpos; linarith
  have hl2 : -1 ≤ Real.log ‖p.2‖ := by
    have := Real.one_sub_inv_le_log_of_pos hpos
    have hi : ‖p.2‖⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hpos (by norm_num)]; linarith
    linarith
  have hbt : g.twists.radialTwist (logNorm p.2) = 0 := g.twists.radialTwist_eq_zero _ (abs_le.mpr ⟨hl2, hl1⟩)
  have hone : ‖p.2⁻¹ - 1‖ ≤ cutoffRadius := by
    rw [show p.2⁻¹ - 1 = -(p.2 - 1) / p.2 by field_simp; ring, norm_div, norm_neg,
      div_le_iff₀ hpos, he]
    nlinarith
  have hpp : cutoffOneSubAtThreePoints p.2⁻¹ = localCoordAtOne p.2 := by rw [hP.cutoffOneSub_eq_neg_localCoordAtOne _ hone, localCoordAtOne_inv _ hw0, neg_neg]
  simp only [GluingData.fromNormalized, hbt, hpp, zero_div, ofReal_zero, neg_zero, zero_mul, exp_zero, mul_one]

end MonopoleEquations.FaceFoldingNormalization
