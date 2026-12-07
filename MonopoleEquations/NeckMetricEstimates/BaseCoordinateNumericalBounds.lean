import MonopoleEquations.NeckMetricEstimates.InjectiveFDeriv
open scoped ContDiff Topology ComplexConjugate Real
open Set Filter Metric FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.BaseCoordinateInvertibility
open MonopoleEquations.BubbleGluing

theorem numerical_bounds_of_standingHypotheses {K : BubblingData} {D : ℝ × ℝ → ℂ} {CB : ℝ} (h : K.StandingHypotheses D CB) :
    10 ^ 6 ≤ K.gluing.depth ∧ 0 ≤ K.constants.initialDepth ∧ K.constants.initialDepth + 1 ≤ K.constants.lengthOffset ∧ K.constants.lengthOffset ≤ K.gluing.depth / 1000 ∧ 1 ≤ CB ∧
      CB ≤ K.gluing.depth / 1000 := by
  obtain ⟨hN, -, -, hCB, h1000, hs1, hs1A, -⟩ := h
  obtain ⟨hA, hκ, hκ1, -, hlarge⟩ := hN
  have hs0 : 0 ≤ √K.gluing.depth := Real.sqrt_nonneg _
  have hκs : K.kappa * √K.gluing.depth ≤ 1 / 10 ^ 6 * √K.gluing.depth := mul_le_mul_of_nonneg_right hκ1 hs0
  have hs : 10 ^ 8 ≤ √K.gluing.depth := by linarith
  have hL : 0 < K.gluing.depth := Real.sqrt_pos.1 (by linarith)
  have hss : √K.gluing.depth * √K.gluing.depth = K.gluing.depth := Real.mul_self_sqrt hL.le
  have hL2 : 10 ^ 8 * √K.gluing.depth ≤ K.gluing.depth := by nlinarith
  refine ⟨by nlinarith, hs1, by linarith, ?_, hCB, ?_⟩ <;> nlinarith

theorem smoothRamp_nonneg {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : 0 ≤ smoothRamp a s := by
  simp only [smoothRamp, smoothStep]
  rcases le_or_gt s a with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
  · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)

theorem smoothRamp_le_max {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : smoothRamp a s ≤ max s 0 := by
  simp only [smoothRamp, smoothStep]
  rcases le_or_gt s a with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
  · calc s * Real.smoothTransition (s - a) ≤ s * 1 :=
          mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one _) (by linarith)
      _ ≤ max s 0 := by simp

theorem smoothRamp_eq_self_of_le {a s : ℝ} (h : a + 1 ≤ s) : smoothRamp a s = s := by
  simp only [smoothRamp, smoothStep]
  rw [Real.smoothTransition.one_of_one_le (by linarith)]; ring

theorem triangularEndDepthSum_horizontalNeg (c : ConstantChoice) (w : ℂ) : c.triangularEndDepthSum .horizontalNeg w = smoothRamp c.initialDepth (-2 * logNorm w) + smoothRamp c.initialDepth (2 * logNorm w) := by
  simp [ConstantChoice.triangularEndDepthSum, ConstantChoice.neighbourDepth, Fin.sum_univ_three, cornerInTriangle, endDepth, isVertical]

theorem logNorm_twistedBaseCoord (g : GluingData) (u : ℂ) : logNorm (g.twistedBaseCoord u) = logNorm (g.normalizedBaseCoord u) := by
  simp [GluingData.twistedBaseCoord, logNorm, Complex.norm_exp]

theorem normalizedBaseCoord_eq (g : GluingData) (u : ℂ) : g.normalizedBaseCoord u = g.horizontalNegBaseCoord (localCoordAtOne (Complex.exp u)) := rfl

theorem abs_logNorm_normalizedBaseCoord_lt {g : GluingData} (hL : 0 < g.depth) {z : ℂ} (hz : z ∈ g.cuspComplement) {j k : ℤ} (hjk : ‖z - g.torusLattice j k‖ < 1) :
    |logNorm (g.normalizedBaseCoord (z - g.torusLattice j k))| < g.depth / 4 := by
  have h := (hz j k hjk).2.2
  have hr : 0 < g.heightUnit := by unfold GluingData.heightUnit; positivity
  unfold GluingData.scaledLogNorm at h
  rw [abs_div, abs_of_pos hr, div_lt_iff₀ hr] at h
  unfold GluingData.heightUnit at h
  rw [normalizedBaseCoord_eq]; linarith

theorem abs_logNorm_gt_of_scaledLogNorm_gt {g : GluingData} (hL : 0 < g.depth) {u : ℂ} (h : 240 < |g.scaledLogNorm u|) : 240 / 1000 * g.depth < |logNorm u| := by
  have hr : 0 < g.heightUnit := by unfold GluingData.heightUnit; positivity
  unfold GluingData.scaledLogNorm at h
  rw [abs_div, abs_of_pos hr, lt_div_iff₀ hr] at h
  unfold GluingData.heightUnit at h
  linarith

theorem seven_lt_exp_two : 7 < Real.exp 2 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

theorem logNorm_localCoordAtOne_nonneg {w : ℂ} (hw : 2 ≤ |logNorm w|) : 0 ≤ logNorm (localCoordAtOne w) ∧ w + 1 ≠ 0 ∧ w ≠ 0 := by
  have hw0 : w ≠ 0 := by
    rintro rfl; norm_num [logNorm] at hw
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have e7 := seven_lt_exp_two
  have hcase : 7 < ‖w‖ ∨ ‖w‖ < 1 / 7 := by
    unfold logNorm at hw
    rcases le_abs'.1 hw with h | h
    · right
      have h1 : ‖w‖ ≤ Real.exp (-2) := (Real.log_le_iff_le_exp hn).1 (by linarith)
      have h2 : Real.exp (-2) = (Real.exp 2)⁻¹ := by rw [Real.exp_neg]
      have h3 : (Real.exp 2)⁻¹ < 1 / 7 := by rw [inv_eq_one_div]; exact div_lt_div_of_pos_left one_pos (by norm_num) e7
      linarith
    · left
      have h1 : Real.exp 2 ≤ ‖w‖ := (Real.le_log_iff_exp_le hn).1 h
      linarith
  have hs1 : ‖w‖ - 1 ≤ ‖w - 1‖ := by simpa using norm_sub_norm_le w 1
  have hs2 : 1 - ‖w‖ ≤ ‖w - 1‖ := by simpa [norm_sub_rev] using norm_sub_norm_le (1 : ℂ) w
  have hs3 : ‖w + 1‖ ≤ ‖w‖ + 1 := by simpa using norm_add_le w 1
  have hs4 : ‖w‖ - 1 ≤ ‖w + 1‖ := by simpa using norm_sub_norm_le w (-1)
  have hs5 : 1 - ‖w‖ ≤ ‖w + 1‖ := by simpa [add_comm] using norm_sub_norm_le (1 : ℂ) (-w)
  have hpos : 0 < ‖w + 1‖ := by rcases hcase with h | h <;> linarith
  refine ⟨?_, norm_pos_iff.1 hpos, hw0⟩
  unfold logNorm
  apply Real.log_nonneg
  have : ‖localCoordAtOne w‖ = 2 * ‖w - 1‖ / ‖w + 1‖ := by simp [localCoordAtOne, norm_div, norm_mul]
  rw [this, le_div_iff₀ hpos]
  rcases hcase with h | h <;> linarith

end MonopoleEquations.BaseCoordinateInvertibility
