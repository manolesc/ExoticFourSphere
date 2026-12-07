import MonopoleEquations.QuotientGluingModel.HorizontalLogNormBounds
open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Metric Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.TubeStripMembership
open MonopoleEquations.BubbleGluing

lemma relativeNormalSize_fromNormalized_vertical (g : GluingData) (D : TubeFace) (hD : D = .vertical ∨ D = .verticalDeck ∨ D = .verticalInv) (p : ComplexTwoSpace) :
    relativeNormalSize g.params D (g.fromNormalized D p) = ‖p.1‖ * Real.exp (-g.depth / 2 - neckProfileAtZero p.2) / Real.sqrt (g.params.interpolatedNorm p.2) := by
  rcases hD with rfl | rfl | rfl <;>
    simp only [relativeNormalSize, GluingData.fromNormalized, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma relativeNormalSize_fromNormalized_verticalInvDeck (g : GluingData) (p : ComplexTwoSpace) :
    relativeNormalSize g.params .verticalInvDeck (g.fromNormalized .verticalInvDeck p) = ‖p.1‖ * Real.exp (-g.depth / 2 - neckProfileAtInfinity p.2) / Real.sqrt (g.params.interpolatedNorm p.2) := by
  simp only [relativeNormalSize, GluingData.fromNormalized, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

lemma interpolatedNorm_pos_and_add_log_le_of_exp_le (g : GluingData) (p : ComplexTwoSpace) (h1 : p.1 ≠ 0) (hρ : logNorm p.1 ≤ g.depth / 20) (R : ℝ)
    (hrel : Real.exp (-g.depth / 100) ≤ ‖p.1‖ * Real.exp (-g.depth / 2 - R) / Real.sqrt (g.params.interpolatedNorm p.2)) :
    0 < g.params.interpolatedNorm p.2 ∧ R + Real.log (g.params.interpolatedNorm p.2) / 2 ≤ -(11 / 25) * g.depth := by
  have ha : 0 < ‖p.1‖ := norm_pos_iff.2 h1
  have hs : 0 < Real.sqrt (g.params.interpolatedNorm p.2) := by
    rcases (Real.sqrt_nonneg (g.params.interpolatedNorm p.2)).lt_or_eq with h | h
    · exact h
    · rw [← h, div_zero] at hrel; linarith [Real.exp_pos (-g.depth / 100)]
  have hLL : 0 < g.params.interpolatedNorm p.2 := Real.sqrt_pos.1 hs
  refine ⟨hLL, ?_⟩
  have hpos : 0 < ‖p.1‖ * Real.exp (-g.depth / 2 - R) / Real.sqrt (g.params.interpolatedNorm p.2) := by positivity
  have hl := (Real.le_log_iff_exp_le hpos).2 hrel
  rw [Real.log_div (by positivity) hs.ne', Real.log_mul ha.ne' (Real.exp_pos _).ne', Real.log_exp,
    Real.log_sqrt hLL.le] at hl
  have : logNorm p.1 = Real.log ‖p.1‖ := rfl
  linarith

lemma cutoffNearOne_eq_one_of_norm_sub_one_le (k : Parameters) (hc : 0 < k.cutoffRadius) (w : ℂ) (h : ‖w - 1‖ ≤ k.cutoffRadius) : k.cutoffNearOne w = 1 := by
  unfold Parameters.cutoffNearOne smoothCutoff
  apply Real.smoothTransition.one_of_one_le
  rw [Complex.normSq_eq_norm_sq]
  have : ‖w - 1‖ ^ 2 / k.cutoffRadius ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; gcongr
  linarith

lemma cutoffRadius_half_le_interpolatedNorm (k : Parameters) (hc : 0 < k.cutoffRadius) (hc1 : k.cutoffRadius < 1 / 1000) (w : ℂ) (h : k.cutoffRadius < ‖w - 1‖) :
    k.cutoffRadius / 2 ≤ k.interpolatedNorm w := by
  unfold Parameters.interpolatedNorm
  have h0 : 0 ≤ k.cutoffNearOne w := Real.smoothTransition.nonneg _
  have h1 : k.cutoffNearOne w ≤ 1 := Real.smoothTransition.le_one _
  rcases h0.lt_or_eq with hp | hz
  · have ht : ‖w - 1‖ < 2 * k.cutoffRadius := by
      by_contra hc2
      push Not at hc2
      have : k.cutoffNearOne w = 0 := by
        unfold Parameters.cutoffNearOne smoothCutoff
        apply Real.smoothTransition.zero_of_nonpos
        rw [Complex.normSq_eq_norm_sq]
        have : 2 ≤ ‖w - 1‖ ^ 2 / k.cutoffRadius ^ 2 := by
          rw [le_div_iff₀ (by positivity)]; nlinarith
        linarith
      linarith
    have hw1 : ‖w + 1‖ ≤ 3 := by
      have : w + 1 = (w - 1) + 2 := by ring
      rw [this]; refine (norm_add_le _ _).trans ?_; simp; linarith
    have hw0 : w + 1 ≠ 0 := by
      intro h0
      have : w - 1 = -2 := by linear_combination h0
      rw [this] at ht; norm_num at ht; linarith
    have hX : 2 * k.cutoffRadius / 3 ≤ ‖localCoordAtOne w‖ := by
      unfold localCoordAtOne
      rw [norm_div, norm_mul, le_div_iff₀ (norm_pos_iff.2 hw0)]
      simp only [Complex.norm_ofNat]
      nlinarith [norm_nonneg (w + 1)]
    nlinarith
  · rw [← hz]; linarith

lemma one_le_norm_transitionAtZero (c : ℝ) (hc : c < 1 / 1000) (w : ℂ) (h : ‖w - 1‖ ≤ c) : 1 ≤ ‖transitionAtZero w‖ := by
  unfold transitionAtZero
  have e1 : (2 : ℂ) - w = 1 - (w - 1) := by ring
  have e2 : w = 1 + (w - 1) := by ring
  have h2 : ‖(2 : ℂ) - w‖ ≤ 1 + c := by
    rw [e1]; refine (norm_sub_le _ _).trans ?_; simp; linarith
  have h3 : 1 - c ≤ ‖(2 : ℂ) - w‖ := by
    rw [e1]; have := norm_sub_norm_le (1 : ℂ) (w - 1); simp at this; linarith
  have h4 : 1 - c ≤ ‖w‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-(w - 1)); simp at this
    have e3 : ‖(1 : ℂ) + (w - 1)‖ = ‖w‖ := by rw [← e2]
    have := norm_sub_norm_le (1 : ℂ) (-(w - 1))
    rw [sub_neg_eq_add, e3, norm_neg] at this; simp at this; linarith
  rw [norm_div, norm_mul, le_div_iff₀ (by linarith)]
  simp only [Complex.norm_ofNat]
  linarith

lemma one_le_norm_transitionAtInfinity (c : ℝ) (hc : c < 1 / 1000) (w : ℂ) (h : ‖w - 1‖ ≤ c) : 1 ≤ ‖transitionAtInfinity w‖ := by
  unfold transitionAtInfinity
  have e1 : 2 * w - 1 = 1 + 2 * (w - 1) := by ring
  have h2 : ‖2 * w - 1‖ ≤ 1 + 2 * c := by
    rw [e1]; refine (norm_add_le _ _).trans ?_; rw [norm_mul]; simp; linarith
  have h3 : 1 - 2 * c ≤ ‖2 * w - 1‖ := by
    rw [e1]; have := norm_sub_norm_le (1 : ℂ) (-(2 * (w - 1)))
    rw [sub_neg_eq_add, norm_neg, norm_mul] at this; simp at this; linarith
  rw [norm_div, le_div_iff₀ (by linarith)]
  simp only [Complex.norm_ofNat]
  linarith

lemma logNorm_localCoordAtOne_le_or_logNorm_le_of_vertical (g : GluingData) (hP : g.CutoffProfileProperties) (p : ComplexTwoSpace) (h1 : p.1 ≠ 0) (hρ : logNorm p.1 ≤ g.depth / 20) (f : ℂ → ℂ)
    (hf : ‖p.2 - 1‖ ≤ g.params.cutoffRadius → 1 ≤ ‖f p.2‖) (R : ℝ)
    (hR : R = (smoothRampFromFour (-logNorm (localCoordAtOne p.2)) - smoothRampFromFour (-logNorm (f p.2))) / 4)
    (hrel : Real.exp (-g.depth / 100) ≤ ‖p.1‖ * Real.exp (-g.depth / 2 - R) / Real.sqrt (g.params.interpolatedNorm p.2)) :
    logNorm (localCoordAtOne p.2) ≤ -(22 / 25) * g.depth ∨ logNorm (f p.2) ≤ -(17 / 10) * g.depth := by
  obtain ⟨hLL, hc⟩ := interpolatedNorm_pos_and_add_log_le_of_exp_le g p h1 hρ R hrel
  obtain ⟨hdel, hc0, hc1, hdel2⟩ := hP.tubeRadius_bounds
  have hL' := hP.depth_ge
  have hphiX := (hP.smoothRamp_nonneg_and_le_max (-logNorm (localCoordAtOne p.2))).1
  rcases le_or_gt ‖p.2 - 1‖ g.params.cutoffRadius with hA | hB
  · left
    have hLLX : g.params.interpolatedNorm p.2 = ‖localCoordAtOne p.2‖ := by
      unfold Parameters.interpolatedNorm; rw [cutoffNearOne_eq_one_of_norm_sub_one_le g.params hc0 p.2 hA]; ring
    have hf0 : smoothRampFromFour (-logNorm (f p.2)) = 0 := by
      apply hP.smoothRamp_eq_zero_of_le
      have : 0 ≤ logNorm (f p.2) := Real.log_nonneg (hf hA)
      linarith
    rw [hR, hf0, hLLX] at hc
    have : logNorm (localCoordAtOne p.2) = Real.log ‖localCoordAtOne p.2‖ := rfl
    linarith
  · right
    have hLo := cutoffRadius_half_le_interpolatedNorm g.params hc0 hc1 p.2 hB
    have hlogc : -g.depth / 1000 < 4 * Real.log g.params.cutoffRadius := by
      have e : (4 : ℝ) * Real.log g.params.cutoffRadius = Real.log (g.params.cutoffRadius ^ 4) := by rw [Real.log_pow]; norm_num
      rw [e]
      apply (Real.lt_log_iff_exp_lt (by positivity)).2
      have : g.params.cutoffRadius ^ 4 / 1000 ≤ g.params.cutoffRadius ^ 4 := by
        have : 0 ≤ g.params.cutoffRadius ^ 4 := by positivity
        linarith
      linarith
    have hlogLL : Real.log (g.params.cutoffRadius / 2) ≤ Real.log (g.params.interpolatedNorm p.2) := Real.log_le_log (by positivity) hLo
    rw [Real.log_div hc0.ne' (by norm_num)] at hlogLL
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hphif := (hP.smoothRamp_nonneg_and_le_max (-logNorm (f p.2))).2
    rw [hR] at hc
    rcases le_total (-logNorm (f p.2)) 0 with hs | hs
    · rw [max_eq_right hs] at hphif; nlinarith
    · rw [max_eq_left hs] at hphif; nlinarith

end MonopoleEquations.TubeStripMembership
