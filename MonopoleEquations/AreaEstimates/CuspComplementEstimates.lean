import MonopoleEquations.AreaEstimates.GluingHypotheses
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter MeasureTheory FourManifoldQuotient Complex
noncomputable section
namespace MonopoleEquations.CuspComplementCover
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.BubbleGluing.BaseGeometryConditions

theorem localCoordAtOne_conj (w : ℂ) : localCoordAtOne (conj w) = conj (localCoordAtOne w) := by
  simp only [localCoordAtOne, map_div₀, map_mul, map_sub, map_add, map_one, map_ofNat]

theorem eq_of_localCoordAtOne_eq {a b : ℂ} (ha : a + 1 ≠ 0) (hb : b + 1 ≠ 0) (h : localCoordAtOne a = localCoordAtOne b) : a = b := by
  unfold localCoordAtOne at h
  rw [div_eq_div_iff ha hb] at h
  linear_combination h / 4

theorem add_one_ne_zero_of_localCoordAtOne_ne_zero {u : ℂ} (hu : localCoordAtOne u ≠ 0) : u + 1 ≠ 0 := by
  intro h; apply hu
  have : u = -1 := by linear_combination h
  rw [this]; simp [localCoordAtOne]

theorem triangularEndDepthSum_horizontalNeg_eq (c : ConstantChoice) (w : ℂ) : c.triangularEndDepthSum .horizontalNeg w = smoothRamp c.initialDepth (-2 * logNorm w) + smoothRamp c.initialDepth (2 * logNorm w) := by
  simp [ConstantChoice.triangularEndDepthSum, ConstantChoice.neighbourDepth, endDepth, isVertical, cornerInTriangle, Fin.sum_univ_three]

theorem triangularEndDepthSum_horizontalNeg_eq_of_norm_eq (c : ConstantChoice) {w w' : ℂ} (h : ‖w‖ = ‖w'‖) : c.triangularEndDepthSum .horizontalNeg w = c.triangularEndDepthSum .horizontalNeg w' := by
  rw [triangularEndDepthSum_horizontalNeg_eq, triangularEndDepthSum_horizontalNeg_eq]; simp only [logNorm, h]

theorem smoothRamp_eq_zero_of_le {a s : ℝ} (h : s ≤ a) : smoothRamp a s = 0 := by
  simp [smoothRamp, Real.smoothTransition.zero_of_nonpos (by linarith : s - a ≤ 0)]

theorem triangularEndDepthSum_horizontalNeg_eq_zero_of_abs_le (c : ConstantChoice) (hs : 20 ≤ c.initialDepth) {w : ℂ} (h : |logNorm w| ≤ 2) : c.triangularEndDepthSum .horizontalNeg w = 0 := by
  have := abs_le.1 h
  rw [triangularEndDepthSum_horizontalNeg_eq, smoothRamp_eq_zero_of_le (by linarith), smoothRamp_eq_zero_of_le (by linarith)]; simp

theorem exp_neg_le_one_div_add_one (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (x + 1) := by
  rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])

theorem eq_zero_of_abs_intCast_mul_two_pi_le {n : ℤ} {x : ℝ} (h : x = n * (2 * π)) (hx : |x| ≤ π + 1 / 2) : n = 0 := by
  have hx' := abs_le.1 hx
  have hpi := Real.pi_gt_three
  by_contra hn
  rcases (by omega : 1 ≤ n ∨ n ≤ -1) with h1 | h1
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h1
    nlinarith
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast h1
    nlinarith

theorem norm_le_of_norm_localCoordAtOne_exp_le (hA : TwoArtanhHalfProperties) {W : ℂ} (him : |W.im| ≤ π) (h0 : localCoordAtOne (exp W) ≠ 0)
    (h1 : ‖localCoordAtOne (exp W)‖ ≤ 1 / 4) : ‖W‖ ≤ 3 / 2 * ‖localCoordAtOne (exp W)‖ := by
  set ζ := localCoordAtOne (exp W) with hζ
  have hr := hA.localCoord_exp_twoArtanhHalf ζ (by linarith)
  have hs := hA.norm_twoArtanhHalf_bounds ζ (by linarith)
  have heq : exp W = exp (twoArtanhHalf ζ) :=
    eq_of_localCoordAtOne_eq (add_one_ne_zero_of_localCoordAtOne_ne_zero h0) (add_one_ne_zero_of_localCoordAtOne_ne_zero (by rw [hr.1]; exact h0)) (by rw [hr.1])
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 heq
  have hW' : ‖twoArtanhHalf ζ‖ ≤ 3 / 8 := by linarith [hs.2]
  have him' : |(twoArtanhHalf ζ).im| ≤ 3 / 8 := (abs_im_le_norm _).trans hW'
  have hn0 : n = 0 := by
    refine eq_zero_of_abs_intCast_mul_two_pi_le (x := W.im - (twoArtanhHalf ζ).im) (by rw [hn]; simp) ?_
    have := abs_sub W.im (twoArtanhHalf ζ).im
    linarith
  rw [hn, hn0]; simpa using hs.2

variable {P : LengthIndependentData} {g : GluingData}

theorem initialDepth_baseModulus_depth_bounds (h : P.GluingHypotheses g) : 20 ≤ P.constants.initialDepth ∧ 2300 ≤ P.baseModulus ∧ 1000 * P.baseModulus ≤ g.depth := by
  have ok := h.standardHypotheses.isAdmissible
  have h1 := ok.twenty_le_initialDepth; have h2 := ok.one_le_lengthOffset; have h3 := ok.initialDepth_add_two_le_terminalDepth; have h4 := ok.hundred_mul_terminalDepth_add_lengthOffset_le; have h5 := ok.one_le_neckShift
  have h6 := ok.ten_mul_radius_le_stretchThreshold
  have h7 := h.le_depth
  simp only [LengthIndependentData.collarLength, LengthIndependentData.halfBaseModulus, LengthIndependentData.bumpRadius] at h6 h7
  refine ⟨h1, by linarith, by linarith⟩

theorem exp_neg_mul_bounds_of_le {L : ℝ} (hL : 1000 ≤ L) : 3 * Real.exp (-(2 * L)) ≤ Real.exp (-(6 / 5 * L)) ∧
    Real.exp (-(2 * L)) = Real.exp (-(6 / 5 * L)) * Real.exp (-(4 / 5 * L)) ∧
    Real.exp (-(4 / 5 * L)) ≤ 1 / 8 ∧ Real.exp (-(6 / 5 * L)) ≤ 1 / 8 ∧ Real.exp (-(2 * L)) ≤ 1 / 8 := by
  have e1 : Real.exp (-(6 / 5 * L)) = Real.exp (-(2 * L)) * Real.exp (4 / 5 * L) := by
    rw [← Real.exp_add]; ring_nf
  have e2 : Real.exp (-(2 * L)) = Real.exp (-(6 / 5 * L)) * Real.exp (-(4 / 5 * L)) := by
    rw [← Real.exp_add]; ring_nf
  have a1 := exp_neg_le_one_div_add_one (4 / 5 * L) (by linarith)
  have a2 := exp_neg_le_one_div_add_one (6 / 5 * L) (by linarith)
  have a3 := exp_neg_le_one_div_add_one (2 * L) (by linarith)
  have b1 : 1 / (4 / 5 * L + 1) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have b2 : 1 / (6 / 5 * L + 1) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have b3 : 1 / (2 * L + 1) ≤ 1 / 8 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  refine ⟨?_, e2, by linarith, by linarith, by linarith⟩
  rw [e1]; nlinarith [Real.add_one_le_exp (4 / 5 * L), Real.exp_pos (-(2 * L))]

theorem mem_offPunctures_of_mem_cuspComplement (h : P.GluingHypotheses g) (hD : P.CoordinateCorrespondence g) {z} (hz : z ∈ g.cuspComplement) : z ∈ offPunctures g.depth := by
  obtain ⟨_, hl0, hL⟩ := initialDepth_baseModulus_depth_bounds h
  exact ((h.standardHypotheses.modulusChangeSpec.map_latticeIndex g.depth P.baseModulus (by linarith) (by linarith) z).2.2.2.2).1 ((hD.mem_cuspComplement_iff z).1.1 hz).1

theorem mem_cuspComplement_of_cuspDepth_lt (h : P.GluingHypotheses g) (hD : P.CoordinateCorrespondence g) {z} (hs : z ∈ offPunctures g.depth) (hb : cuspDepth P.constants g.depth z < g.depth / 2) :
    z ∈ g.cuspComplement := by
  obtain ⟨_, hl0, hL⟩ := initialDepth_baseModulus_depth_bounds h
  refine (hD.mem_cuspComplement_iff z).1.2 ⟨((h.standardHypotheses.modulusChangeSpec.map_latticeIndex g.depth P.baseModulus (by linarith) (by linarith) z).2.2.2.2).2 hs, ?_⟩
  rw [hD.cuspDepth_modulusChange]; exact hb

end MonopoleEquations.CuspComplementCover
