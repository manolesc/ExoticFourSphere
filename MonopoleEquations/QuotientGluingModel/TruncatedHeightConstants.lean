import MonopoleEquations.QuotientGluingModel.TruncatedHeightHypothesis
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TruncatedHeightFunction
open MonopoleEquations.BubbleGluing

lemma depth_pos (g : GluingData) (hP : g.CutoffProfileProperties) : 0 < g.depth := by linarith [hP.depth_ge]
lemma heightUnit_pos (g : GluingData) (hP : g.CutoffProfileProperties) : 0 < g.heightUnit := by unfold GluingData.heightUnit; linarith [hP.depth_ge]
lemma hundred_le_heightUnit (g : GluingData) (hP : g.CutoffProfileProperties) : 100 ≤ g.heightUnit := by unfold GluingData.heightUnit; linarith [hP.depth_ge]
lemma depth_eq (g : GluingData) : g.depth = 1000 * g.heightUnit := by unfold GluingData.heightUnit; ring

lemma heightUnit_mul_scaledLogNorm (g : GluingData) (hP : g.CutoffProfileProperties) (z : ℂ) : g.heightUnit * g.scaledLogNorm z = logNorm z := by
  unfold GluingData.scaledLogNorm; field_simp [(heightUnit_pos g hP).ne']

lemma heightUnit_mul_max_zero (g : GluingData) (hP : g.CutoffProfileProperties) (y : ℝ) : g.heightUnit * max 0 y = max 0 (g.heightUnit * y) := by
  rw [mul_max_of_nonneg _ _ (heightUnit_pos g hP).le, mul_zero]

lemma log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith

lemma neg_heightUnit_div_four_lt_log_cutoffRadius (g : GluingData) (hP : g.CutoffProfileProperties) : -g.heightUnit / 4 < Real.log g.params.cutoffRadius := by
  obtain ⟨hdel, hc0, hc1, hdel2⟩ := hP.tubeRadius_bounds
  have hlogc : -g.depth / 1000 < 4 * Real.log g.params.cutoffRadius := by
    have e : (4 : ℝ) * Real.log g.params.cutoffRadius = Real.log (g.params.cutoffRadius ^ 4) := by rw [Real.log_pow]; norm_num
    rw [e]
    apply (Real.lt_log_iff_exp_lt (by positivity)).2
    have : g.params.cutoffRadius ^ 4 / 1000 ≤ g.params.cutoffRadius ^ 4 := by
      have : 0 ≤ g.params.cutoffRadius ^ 4 := by positivity
      linarith
    linarith
  rw [depth_eq] at hlogc; linarith

lemma cutoffNearOne_neg_one (k : Parameters) (hc : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 1000) : k.cutoffNearOne (-1) = 0 := by
  unfold Parameters.cutoffNearOne smoothCutoff
  apply Real.smoothTransition.zero_of_nonpos
  have : normSq ((-1 : ℂ) - 1) = 4 := by norm_num [Complex.normSq_apply]
  rw [this]
  have : 2 ≤ 4 / k.cutoffRadius ^ 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

lemma eq_neg_one_of_localCoordAtOne_eq_zero (w : ℂ) (h1 : w ≠ 1) (h : localCoordAtOne w = 0) : w = -1 := by
  unfold localCoordAtOne at h
  rcases div_eq_zero_iff.1 h with h | h
  · exfalso; apply h1; have : w - 1 = 0 := by simpa using h
    linear_combination this
  · linear_combination h

lemma interpolatedNorm_pos_and_le_log (g : GluingData) (hP : g.CutoffProfileProperties) (w : ℂ) (h1 : w ≠ 1) :
    0 < g.params.interpolatedNorm w ∧ (logNorm (localCoordAtOne w) ≤ Real.log (g.params.interpolatedNorm w) ∨ Real.log g.params.cutoffRadius ≤ Real.log (g.params.interpolatedNorm w)) := by
  obtain ⟨hdel, hc0, hc1, hdel2⟩ := hP.tubeRadius_bounds
  have h0 : 0 ≤ g.params.cutoffNearOne w := Real.smoothTransition.nonneg _
  have h1' : g.params.cutoffNearOne w ≤ 1 := Real.smoothTransition.le_one _
  by_cases hX : localCoordAtOne w = 0
  · have hw := eq_neg_one_of_localCoordAtOne_eq_zero w h1 hX
    have : g.params.interpolatedNorm w = g.params.cutoffRadius := by
      unfold Parameters.interpolatedNorm; rw [hw, cutoffNearOne_neg_one g.params hc0 hc1]; ring
    rw [this]; exact ⟨hc0, Or.inr le_rfl⟩
  · have hXp : 0 < ‖localCoordAtOne w‖ := norm_pos_iff.2 hX
    rcases le_total ‖localCoordAtOne w‖ g.params.cutoffRadius with hle | hle
    · have : ‖localCoordAtOne w‖ ≤ g.params.interpolatedNorm w := by unfold Parameters.interpolatedNorm; nlinarith
      exact ⟨by linarith, Or.inl (Real.log_le_log hXp this)⟩
    · have : g.params.cutoffRadius ≤ g.params.interpolatedNorm w := by unfold Parameters.interpolatedNorm; nlinarith
      exact ⟨by linarith, Or.inr (Real.log_le_log hc0 this)⟩

lemma norm_mul_exp_div_sqrt_interpolatedNorm_le (g : GluingData) (hP : g.CutoffProfileProperties) (p : ComplexTwoSpace) (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 1) (F : ℂ → ℂ) (R : ℝ)
    (hR : R = (smoothRampFromFour (-logNorm (localCoordAtOne p.2)) - smoothRampFromFour (-logNorm (F p.2))) / 4)
    (hone : ¬ (g.scaledLogNorm (F p.2) + 2000 / 3 < 100 ∧ g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3 < 100))
    (hht : g.scaledLogNorm p.1 + 1 / 4 * max 0 (-500 - (g.scaledLogNorm (F p.2) + 2000 / 3)) +
      1 / 4 * max 0 (-500 - (g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3)) ≤ 2) :
    ‖p.1‖ * Real.exp (-g.depth / 2 - R) / Real.sqrt (g.params.interpolatedNorm p.2) ≤ Real.exp (-g.depth / 100) := by
  obtain ⟨hLL, hlog⟩ := interpolatedNorm_pos_and_le_log g hP p.2 h2
  have ha : 0 < ‖p.1‖ := norm_pos_iff.2 h1
  have hs : 0 < Real.sqrt (g.params.interpolatedNorm p.2) := Real.sqrt_pos.2 hLL
  have hpos : 0 < ‖p.1‖ * Real.exp (-g.depth / 2 - R) / Real.sqrt (g.params.interpolatedNorm p.2) := by positivity
  rw [← Real.log_le_iff_le_exp hpos, Real.log_div (by positivity) hs.ne',
    Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_sqrt hLL.le]
  have hr := heightUnit_pos g hP
  have hr1 := hundred_le_heightUnit g hP
  have hc := neg_heightUnit_div_four_lt_log_cutoffRadius g hP
  have eL := depth_eq g
  have e1 := heightUnit_mul_scaledLogNorm g hP p.1
  have eA := heightUnit_mul_scaledLogNorm g hP (F p.2)
  have eB := heightUnit_mul_scaledLogNorm g hP (localCoordAtOne p.2)
  have hx : logNorm p.1 = Real.log ‖p.1‖ := rfl
  set A := logNorm (F p.2)
  set B := logNorm (localCoordAtOne p.2)
  have hh := mul_le_mul_of_nonneg_left hht hr.le
  rw [mul_add, mul_add, e1, ← mul_assoc, ← mul_assoc, mul_comm g.heightUnit (1 / 4), mul_assoc, mul_assoc,
    heightUnit_mul_max_zero g hP, heightUnit_mul_max_zero g hP] at hh
  set Ma := max 0 (g.heightUnit * (-500 - (g.scaledLogNorm (F p.2) + 2000 / 3))) with hMa
  set M₀ := max 0 (g.heightUnit * (-500 - (g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3))) with hM₀
  have hMa1 : 0 ≤ Ma := le_max_left _ _
  have hM₀_nonneg : 0 ≤ M₀ := le_max_left _ _
  have hMa2 : -500 * g.heightUnit - A - 2000 / 3 * g.heightUnit ≤ Ma := by
    have := le_max_right 0 (g.heightUnit * (-500 - (g.scaledLogNorm (F p.2) + 2000 / 3))); linarith
  have hM₀_ge : -500 * g.heightUnit - B - 2000 / 3 * g.heightUnit ≤ M₀ := by
    have := le_max_right 0 (g.heightUnit * (-500 - (g.scaledLogNorm (localCoordAtOne p.2) + 2000 / 3))); linarith
  have hpA := hP.smoothRamp_nonneg_and_le_max (-A)
  have hpB := (hP.smoothRamp_nonneg_and_le_max (-B)).1
  have hone' : -1700 / 3 * g.heightUnit ≤ A ∨ -1700 / 3 * g.heightUnit ≤ B := by
    by_contra hcon
    push Not at hcon
    apply hone
    constructor
    · have : g.heightUnit * g.scaledLogNorm (F p.2) < g.heightUnit * (-1700 / 3) := by rw [eA]; linarith
      have := lt_of_mul_lt_mul_left this hr.le; linarith
    · have : g.heightUnit * g.scaledLogNorm (localCoordAtOne p.2) < g.heightUnit * (-1700 / 3) := by rw [eB]; linarith
      have := lt_of_mul_lt_mul_left this hr.le; linarith
  rw [hR]
  rcases le_total (-A) 0 with hA0 | hA0
  · rw [max_eq_right hA0] at hpA
    rcases hlog with hl | hl
    · rcases le_total 5 (-B) with hB5 | hB5
      · rw [hP.smoothRamp_eq_self_of_le _ hB5]; rcases hone' with h | h <;> linarith
      · rcases hone' with h | h <;> linarith
    · rcases hone' with h | h <;> linarith
  · rw [max_eq_left hA0] at hpA
    rcases hlog with hl | hl
    · rcases le_total 5 (-B) with hB5 | hB5
      · rw [hP.smoothRamp_eq_self_of_le _ hB5]; rcases hone' with h | h <;> linarith
      · rcases hone' with h | h <;> linarith
    · rcases hone' with h | h <;> linarith

end MonopoleEquations.TruncatedHeightFunction
