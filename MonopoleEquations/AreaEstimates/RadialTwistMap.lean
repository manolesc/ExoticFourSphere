import MonopoleEquations.CuspNeckDensities.ThickPuncturedDiscChartData
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.UntwistedLogCoord
open MonopoleEquations.ThickPuncturedDiscCharts

theorem constants_bounds (P : LengthIndependentData) (hs : P.StandardHypotheses) : 20 ≤ P.constants.initialDepth ∧ 1 ≤ P.constants.lengthOffset ∧ P.constants.initialDepth + 2 ≤ P.constants.terminalDepth ∧
    100 * (P.constants.terminalDepth + P.constants.lengthOffset) ≤ P.baseModulus :=
  ⟨hs.isAdmissible.twenty_le_initialDepth, hs.isAdmissible.one_le_lengthOffset, hs.isAdmissible.initialDepth_add_two_le_terminalDepth, hs.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le⟩

theorem norm_radialTwistMap (P : LengthIndependentData) (a : ℝ) (v : ℂ) : ‖P.radialTwistMap a v‖ = ‖v‖ := by
  unfold LengthIndependentData.radialTwistMap
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem logNorm_radialTwistMap (P : LengthIndependentData) (a : ℝ) (v : ℂ) : logNorm (P.radialTwistMap a v) = logNorm v := by
  unfold logNorm; rw [norm_radialTwistMap]

theorem logNorm_conj (z : ℂ) : logNorm (conj z) = logNorm z := by
  unfold logNorm; rw [Complex.norm_conj]

theorem radialTwistMap_radialTwistMap_neg (P : LengthIndependentData) (a : ℝ) (v : ℂ) : P.radialTwistMap a (P.radialTwistMap (-a) v) = v := by
  have h := logNorm_radialTwistMap P (-a) v
  show P.radialTwistMap (-a) v * exp ((a * P.twists.radialTwist (logNorm (P.radialTwistMap (-a) v)) : ℝ) * I) = v
  rw [h]
  unfold LengthIndependentData.radialTwistMap
  rw [mul_assoc, ← Complex.exp_add]
  have : ((-a * P.twists.radialTwist (logNorm v) : ℝ) : ℂ) * I + ((a * P.twists.radialTwist (logNorm v) : ℝ) : ℂ) * I = 0 := by
    push_cast; ring
  rw [this, Complex.exp_zero, mul_one]

theorem radialTwistMap_neg_one_radialTwistMap_one (P : LengthIndependentData) (v : ℂ) : P.radialTwistMap (-1) (P.radialTwistMap 1 v) = v := by
  have := radialTwistMap_radialTwistMap_neg P (-1) v
  rwa [neg_neg] at this

theorem radialTwistMap_eq_self_of_abs_logNorm_le_one (P : LengthIndependentData) (a : ℝ) (v : ℂ) (h : |logNorm v| ≤ 1) : P.radialTwistMap a v = v := by
  unfold LengthIndependentData.radialTwistMap
  rw [P.twists.radialTwist_eq_zero _ h]
  simp

theorem triangularEndDepthSum_horizontalNeg (c : ConstantChoice) (w : ℂ) : c.triangularEndDepthSum .horizontalNeg w = smoothRamp c.initialDepth (-2 * logNorm w) + smoothRamp c.initialDepth (2 * logNorm w) := by
  simp [ConstantChoice.triangularEndDepthSum, ConstantChoice.neighbourDepth, cornerInTriangle, endDepth, isVertical, Fin.sum_univ_three]

theorem triangularEndDepthSum_conj_radialTwistMap_neg_one (P : LengthIndependentData) (y : ℂ) : P.constants.triangularEndDepthSum .horizontalNeg (conj (P.radialTwistMap (-1) y)) = endDepthSumConj P.constants y := by
  unfold endDepthSumConj
  rw [triangularEndDepthSum_horizontalNeg, triangularEndDepthSum_horizontalNeg, logNorm_conj, logNorm_conj, logNorm_radialTwistMap]

theorem latticePoint_zero_zero (l : ℝ) : rectangularLatticePoint l 0 0 = 0 := by simp [rectangularLatticePoint]

theorem latticeReduce_eq_self_of_norm_lt_two (hath : TwoArtanhHalfProperties) (l : ℝ) (hl : 4 ≤ l) (z : ℂ) (hz : ‖z‖ < 2) : latticeReduce l z = z := by
  have h := ((hath.abs_re_le_abs_im_le_reduce l hl z).2.2 0 0).2.2.2 (by rw [latticePoint_zero_zero, sub_zero]; exact hz)
  unfold latticeReduce
  rw [h.1, h.2, latticePoint_zero_zero, sub_zero]

theorem norm_localCoordAtOne (v : ℂ) : ‖localCoordAtOne v‖ = 2 * ‖v - 1‖ / ‖v + 1‖ := by
  unfold localCoordAtOne
  rw [norm_div, norm_mul]
  norm_num

theorem localCoordAtOne_neg_one : localCoordAtOne (-1) = 0 := by simp [localCoordAtOne]

theorem mul_norm_add_one_lt_of_one_lt_abs_logNorm (c : ℝ) (y : ℂ) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2) (h : 1 < |logNorm y|) :
    c * ‖y + 1‖ < 2 * ‖y - 1‖ := by
  unfold logNorm at h
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
    linarith
  have hr : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h1 : ‖y + 1‖ ≤ ‖y‖ + 1 := by
    have := norm_add_le y 1
    simpa using this
  have h2 : ‖y‖ - 1 ≤ ‖y - 1‖ := by
    have := norm_sub_norm_le y 1
    simpa using this
  have h3 : 1 - ‖y‖ ≤ ‖y - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) y
    rw [norm_sub_rev] at this
    simpa using this
  have he : 2 < Real.exp 1 := by
    have := Real.add_one_lt_exp (x := 1) (by norm_num)
    linarith
  have hcm : c * ‖y + 1‖ ≤ (‖y‖ + 1) / 2 := by
    have : c * ‖y + 1‖ ≤ 1 / 2 * ‖y + 1‖ := by
      apply mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    linarith
  rcases lt_abs.mp h with h | h
  · have : Real.exp 1 < ‖y‖ := (Real.lt_log_iff_exp_lt hr).mp h
    linarith
  · have : Real.log ‖y‖ < -1 := by linarith
    have h4 : ‖y‖ < Real.exp (-1) := (Real.log_lt_iff_lt_exp hr).mp this
    have h5 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg]
      rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    linarith

end MonopoleEquations.UntwistedLogCoord
