import MonopoleEquations.AreaEstimates.EndCoordinateLogDerivBounds
open scoped ContDiff Topology Real ComplexConjugate ENNReal
open Set Metric Filter MeasureTheory Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.EndCoordinateAreaEstimates
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

lemma halfExpNeg_le_norm_sub_one_of_logNorm_localCoordAtOne {w : ℂ} {s : ℝ} (hs : 0 ≤ s) (hw : w ≠ 1) (h : -logNorm (localCoordAtOne w) ≤ s + 1) :
    halfExpNeg s ≤ ‖w - 1‖ := by
  have hd := halfExpNeg_le_one hs
  have two : ∀ w : ℂ, w + 1 = 0 → halfExpNeg s ≤ ‖w - 1‖ := by
    intro w h0
    have : w = -1 := by linear_combination h0
    subst this; norm_num; linarith
  by_cases h1 : w + 1 = 0
  · exact two w h1
  have h2 : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  have hX : localCoordAtOne w ≠ 0 := by unfold localCoordAtOne; exact div_ne_zero (mul_ne_zero two_ne_zero h2) h1
  have hXp : 0 < ‖localCoordAtOne w‖ := norm_pos_iff.mpr hX
  have hge : Real.exp (-(s + 1)) ≤ ‖localCoordAtOne w‖ := by
    rw [← Real.le_log_iff_exp_le hXp]; unfold logNorm at h; linarith
  have hn : 2 * ‖w - 1‖ = ‖localCoordAtOne w‖ * ‖w + 1‖ := by
    unfold localCoordAtOne; rw [norm_div, norm_mul]; field_simp [norm_pos_iff.mpr h1]; simp
  have tri' : (2 : ℝ) ≤ ‖w + 1‖ + ‖w - 1‖ := by
    have := norm_sub_le (w + 1) (w - 1)
    have e : w + 1 - (w - 1) = 2 := by ring
    rw [e] at this; simp at this; linarith
  unfold halfExpNeg at hd ⊢
  rcases le_or_gt 1 ‖w + 1‖ with h3 | h3
  · nlinarith [norm_nonneg (localCoordAtOne w)]
  · linarith

lemma logNorm_exp (W : ℂ) : logNorm (exp W) = W.re := by simp [logNorm, Complex.norm_exp]

lemma scaleOfModulus_mul_le_one_half {c : ConstantChoice} {l x : ℝ} (hA : 0 < c.lengthOffset) (hx : 0 ≤ x) (hl : x ≤ l) : scaleOfModulus c l * (c.lengthOffset + x) ≤ 1 / 2 := by
  unfold scaleOfModulus
  rw [inv_mul_le_iff₀ (by linarith)]; linarith

lemma scaleOfModulus_nonneg {c : ConstantChoice} {l : ℝ} (hA : 0 < c.lengthOffset) (hl : 0 ≤ l) : 0 ≤ scaleOfModulus c l := by
  unfold scaleOfModulus; have : 0 < 2 * l + 2 * c.lengthOffset := by linarith
  positivity

lemma selfInteractionTerm_add_farInteractionTerm_le {A t l : ℝ} (hA : 0 < A) (ht : 0 ≤ t) (hl : 0 ≤ l) (h : t * (A + l) ≤ 1 / 2) :
    selfInteractionTerm A t l + farInteractionTerm A t l ≤ 2 * profileConstant := by
  have := selfInteractionTerm_le hA ht hl h; have := farInteractionTerm_le hA ht hl h; linarith

lemma abs_im_le_pi_of_imagLatticeIndex_eq_zero {W : ℂ} (h : imagLatticeIndex W = 0) : |W.im| ≤ π := by
  unfold imagLatticeIndex at h
  have h' := (round_eq_zero_iff.mp h)
  have hp := Real.pi_pos
  obtain ⟨a, b⟩ := h'
  rw [le_div_iff₀ (by positivity)] at a
  rw [div_lt_iff₀ (by positivity)] at b
  rw [abs_le]; constructor <;> linarith

lemma exp_ne_one_of_abs_im_le_pi {W : ℂ} (h0 : W ≠ 0) (h : |W.im| ≤ π) : exp W ≠ 1 := by
  intro he
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
  have him : W.im = n * (2 * π) := by rw [hn]; simp
  rw [him, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at h
  have hn1 : |(n : ℝ)| ≤ 1 / 2 := by
    have hp := Real.pi_pos
    by_contra hc; have hc := not_le.mp hc; nlinarith
  have : n = 0 := by
    have := abs_le.mp hn1
    have a : (n : ℝ) < 1 := by linarith
    have b : (-1 : ℝ) < n := by linarith
    have a' : n < 1 := by exact_mod_cast a
    have b' : -1 < n := by exact_mod_cast b
    omega
  apply h0; rw [hn, this]; simp

lemma smoothRamp_le_of_le {a x M : ℝ} (ha : 0 ≤ a) (hM : 0 ≤ M) (hx : x ≤ M) : smoothRamp a x ≤ M :=
  (smoothRamp_le_max ha x).trans (max_le hx hM)

lemma basePotential_horizontalDeck_le {c : ConstantChoice} (hs1 : 0 ≤ c.initialDepth) (hs3 : 2 ≤ c.terminalDepth) (hA : 0 < c.lengthOffset) {l : ℝ} (hl : c.terminalDepth + 1 ≤ l)
    {W : ℂ} (hre : 2 * |W.re| ≤ c.terminalDepth + 1) (hW : exp W ≠ 1) (hX : -logNorm (localCoordAtOne (exp W)) ≤ c.terminalDepth + 1) :
    c.basePotential (scaleOfModulus c l) .horizontalDeck (exp W) ≤ areaConstant ((c.terminalDepth + 1) / 2) c.terminalDepth + 6 * profileConstant := by
  have hD : isVertical .horizontalDeck = false := rfl
  rw [basePotential_eq_profileRemainder_add_sum]
  have hw : exp W ≠ 0 := Complex.exp_ne_zero W
  have hR : |logNorm (exp W)| ≤ (c.terminalDepth + 1) / 2 := by rw [logNorm_exp]; linarith
  have h1 := profileRemainder_le_areaConstant hD hs1 hs3 hw hR (halfExpNeg_le_norm_sub_one_of_logNorm_localCoordAtOne (by linarith) hW hX)
  have ht := scaleOfModulus_nonneg (c := c) hA (by linarith : 0 ≤ l)
  have hM : 0 ≤ c.terminalDepth + 1 := by linarith
  have ab := abs_le.mp (show |W.re| ≤ (c.terminalDepth + 1) / 2 by linarith)
  have b0 : c.neighbourDepth .horizontalDeck 0 (exp W) ≤ c.terminalDepth + 1 := smoothRamp_le_of_le hs1 hM (by rw [endDepth_zero_eq_neg_two_mul_logNorm hD, logNorm_exp]; linarith)
  have b1 : c.neighbourDepth .horizontalDeck 1 (exp W) ≤ c.terminalDepth + 1 := smoothRamp_le_of_le hs1 hM (by rw [endDepth_one_eq_two_mul_logNorm hD, logNorm_exp]; linarith)
  have b2 : c.neighbourDepth .horizontalDeck 2 (exp W) ≤ c.terminalDepth + 1 := smoothRamp_le_of_le hs1 hM (by rw [endDepth_two_eq_neg_logNorm_localCoordAtOne hD]; exact hX)
  have p : ∀ j, c.neighbourDepth .horizontalDeck j (exp W) ≤ c.terminalDepth + 1 →
      selfInteractionTerm c.lengthOffset (scaleOfModulus c l) (c.neighbourDepth .horizontalDeck j (exp W)) + farInteractionTerm c.lengthOffset (scaleOfModulus c l) (c.neighbourDepth .horizontalDeck j (exp W)) ≤ 2 * profileConstant := by
    intro j hj
    exact selfInteractionTerm_add_farInteractionTerm_le hA ht (smoothRamp_nonneg hs1 _) (scaleOfModulus_mul_le_one_half hA (smoothRamp_nonneg hs1 _) (hj.trans hl))
  have e : ∀ j, cornerInTriangle .horizontalDeck j = false := by decide
  simp only [Fin.sum_univ_three, e, Bool.false_eq_true, if_false]
  have := p 0 b0; have := p 1 b1; have := p 2 b2
  linarith

end MonopoleEquations.EndCoordinateAreaEstimates

namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.BubbleGluing MonopoleEquations.EndCoordinateAreaEstimates

theorem initialAreaBoundCentral_of_standardHypotheses (P : LengthIndependentData) (hP : P.StandardHypotheses) : P.InitialAreaBoundCentral := by
  have hs1 : (20 : ℝ) ≤ P.constants.initialDepth := hP.isAdmissible.twenty_le_initialDepth
  have hA : (1 : ℝ) ≤ P.constants.lengthOffset := hP.isAdmissible.one_le_lengthOffset
  have hs3 : P.constants.initialDepth + 2 ≤ P.constants.terminalDepth := hP.isAdmissible.initialDepth_add_two_le_terminalDepth
  have hl0 : 100 * (P.constants.terminalDepth + P.constants.lengthOffset) ≤ P.baseModulus := hP.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le
  unfold LengthIndependentData.InitialAreaBoundCentral LengthIndependentData.UniformInitialAreaBound
  set K := areaConstant ((P.constants.terminalDepth + 1) / 2) P.constants.terminalDepth + 6 * profileConstant + (P.constants.terminalDepth + 1) with hK
  set ρ := (P.constants.terminalDepth + 1) / 2 + π with hρ
  refine ⟨Real.exp K * (volume (closedBall (0 : ℂ) ρ)).toReal, ?_⟩
  intro t l _ hl
  dsimp only
  set S := fundamentalRectangle l ∩ offPunctures l ∩ {W : ℂ | 2 * |W.re| ≤ P.constants.terminalDepth + 1 ∧ W ≠ 0 ∧ -logNorm (localCoordAtOne (exp W)) ≤ P.constants.terminalDepth + 1} with hS
  have hpt : ∀ W ∈ S, initialDensity P.constants l t W ≤ K := by
    rintro W ⟨⟨⟨_, hk⟩, _⟩, hre, h0, hX⟩
    have him := abs_im_le_pi_of_imagLatticeIndex_eq_zero hk
    have hne := exp_ne_one_of_abs_im_le_pi h0 him
    have ab := abs_le.mp (show |W.re| ≤ (P.constants.terminalDepth + 1) / 2 by linarith)
    rw [hP.initialDensityProperties.initialDensity_eq_basePotential_add_two_mul_re l t (by linarith) W (by rw [abs_lt]; constructor <;> linarith) hne (by linarith)]
    have := basePotential_horizontalDeck_le (c := P.constants) (l := l) (by linarith) (by linarith) (by linarith) (by linarith) hre hne hX
    linarith
  have hsub : S ⊆ closedBall (0 : ℂ) ρ := by
    rintro W ⟨⟨⟨_, hk⟩, _⟩, hre, _, _⟩
    have him := abs_im_le_pi_of_imagLatticeIndex_eq_zero hk
    rw [mem_closedBall, dist_zero_right]
    have := Complex.norm_le_abs_re_add_abs_im W
    linarith
  calc ∫⁻ W in S, ENNReal.ofReal (Real.exp (initialDensity P.constants l t W))
      ≤ ∫⁻ _ in S, ENNReal.ofReal (Real.exp K) :=
        setLIntegral_mono measurable_const
          (fun W hW => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hpt W hW)))
    _ = ENNReal.ofReal (Real.exp K) * volume S := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (Real.exp K) * volume (closedBall (0 : ℂ) ρ) := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_mul (Real.exp_pos K).le, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]

theorem sheetAreaEstimate_holds : SheetAreaEstimate := fun P hP => initialAreaBoundCentral_of_standardHypotheses P hP

instance instFactSheetAreaEstimate : Fact SheetAreaEstimate := ⟨sheetAreaEstimate_holds⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
