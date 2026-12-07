import MonopoleEquations.AreaEstimates.NearPunctureLocalLog
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NearPunctureCoordinates
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem le_baseModulus {P : LengthIndependentData} (hP : P.StandardHypotheses) : 2300 ≤ P.baseModulus := by
  have h := hP.isAdmissible; linarith [h.hundred_mul_terminalDepth_add_lengthOffset_le, h.twenty_le_initialDepth, h.one_le_lengthOffset, h.initialDepth_add_two_le_terminalDepth]

theorem exp_neg_le_inv_add_one {T : ℝ} (hT : 0 ≤ T) : Real.exp (-T) ≤ 1 / (T + 1) := by
  rw [Real.exp_neg, one_div]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp T])

theorem norm_le_exp_of_logNorm_le {w : ℂ} {T : ℝ} (h0 : w ≠ 0) (h : logNorm w ≤ -T) : ‖w‖ ≤ Real.exp (-T) :=
  (Real.log_le_iff_le_exp (norm_pos_iff.mpr h0)).mp h

theorem logNorm_zero : logNorm 0 = 0 := by simp [logNorm]

theorem twistCoordOfLog_neg_puncturePos {l : ℝ} (h : LengthIndependentData.PunctureCoordSpec l) : twistCoordOfLog l (-puncturePos l) = 0 := by
  have h1 : ((Real.exp (2 * l) : ℝ) : ℂ) * localCoordAtOne (exp (((-puncturePos l : ℝ)) : ℂ)) = -1 / 2 := by
    have := h.localCoordAtOne_exp_puncturePos.2
    push_cast at this ⊢
    rw [this]
    have e' : Complex.exp (2 * (l : ℂ)) * Complex.exp (-(2 * (l : ℂ))) = 1 := by
      rw [← Complex.exp_add]; simp
    linear_combination (-1 / 2 : ℂ) * e'
  simp only [twistCoordOfLog]
  push_cast at h1 ⊢
  rw [h1]; norm_num [twistCoordinate]

theorem one_le_norm_localCoordAtOne {v : ℂ} (h : ‖v‖ ≤ 1 / 100 ∨ 100 ≤ ‖v‖) : 1 ≤ ‖localCoordAtOne v‖ := by
  have a1 := norm_add_le v 1
  have a2 := norm_sub_norm_le v 1
  have a3 := norm_sub_norm_le (1 : ℂ) v
  rw [norm_sub_rev (1 : ℂ) v] at a3
  simp only [norm_one] at a1 a2 a3
  have hv1 : v + 1 ≠ 0 := by
    intro e; have : v = -1 := by linear_combination e
    rw [this] at h; norm_num at h
  have hp : 0 < ‖v + 1‖ := norm_pos_iff.mpr hv1
  rw [localCoordAtOne, norm_div, norm_mul]
  simp only [Complex.norm_ofNat]
  rw [le_div_iff₀ hp]
  rcases h with h | h <;> nlinarith [norm_nonneg v]

theorem ne_punctures_and_norm_small_of_deep_cusp [Fact PunctureEstimatesHold] {P : LengthIndependentData} (hP : P.StandardHypotheses) {x : ℂ} (hx : ‖x‖ < 1) (hT : 100 ≤ |logNorm (twistCoordOfLog P.baseModulus x)|) :
    twistCoordOfLog P.baseModulus x ≠ 0 ∧ x ≠ puncturePos P.baseModulus ∧ x ≠ -puncturePos P.baseModulus ∧ x.re ≠ 0 ∧ ‖x‖ < 1 / 400 ∧ x ≠ 0 ∧
      ‖localCoordAtOne (exp x)‖ ≤ Real.exp (-(2 * P.baseModulus)) := by
  have hl := le_baseModulus hP
  have H : LengthIndependentData.PunctureCoordSpec P.baseModulus := (Fact.out : PunctureEstimatesHold) P.baseModulus (by linarith)
  have hv0 : twistCoordOfLog P.baseModulus x ≠ 0 := by
    intro e; rw [e, logNorm_zero] at hT; norm_num at hT
  have hpp := H.puncturePos_bounds
  have hpun : 0 < puncturePos P.baseModulus := lt_of_lt_of_le (by positivity) hpp.1
  have hx2 : ‖x‖ < 2 := by linarith
  have hnm : x ≠ -puncturePos P.baseModulus := by
    intro e; rw [e, twistCoordOfLog_neg_puncturePos H] at hv0; exact hv0 rfl
  have hnp : x ≠ puncturePos P.baseModulus := by
    intro e
    have := ((H.analyticAt_twistCoordOfLog x hx2 hnm).2.2.2.1).mpr e
    exact hv0 this
  have hre : x.re ≠ 0 := by
    intro e
    have := H.abs_logNorm_le_two_of_between x hx2 (Or.inl (by rw [e]; simp; linarith))
    linarith
  have hE : Real.exp (-(2 * P.baseModulus)) ≤ 1 / (2 * P.baseModulus + 1) := exp_neg_le_inv_add_one (by linarith)
  have hE' : 1 / (2 * P.baseModulus + 1) ≤ 1 / 4601 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hsm : ‖x‖ < 1 / 400 := by
    have hc := H.abs_logNorm_sub_le_three x hx2 hnp hnm
    rcases le_or_gt (logNorm (twistCoordOfLog P.baseModulus x)) 0 with hs | hs
    · rw [abs_of_nonpos hs] at hT
      have h1 := (hc.1 (by linarith))
      rw [abs_le] at h1
      have h2 : logNorm (x - puncturePos P.baseModulus) ≤ -(2 * P.baseModulus) := by linarith
      have h3 := norm_le_exp_of_logNorm_le (sub_ne_zero.mpr hnp) h2
      have h4 : ‖x‖ ≤ ‖x - puncturePos P.baseModulus‖ + puncturePos P.baseModulus := by
        have := norm_add_le (x - puncturePos P.baseModulus) (puncturePos P.baseModulus : ℂ)
        simp only [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpun] at this
        exact this
      linarith
    · rw [abs_of_pos hs] at hT
      have h1 := (hc.2 (by linarith))
      rw [abs_le] at h1
      have h2 : logNorm (x + puncturePos P.baseModulus) ≤ -(2 * P.baseModulus) := by linarith
      have hne : x + puncturePos P.baseModulus ≠ 0 := by
        intro e; exact hnm (by linear_combination e)
      have h3 := norm_le_exp_of_logNorm_le hne h2
      have h4 : ‖x‖ ≤ ‖x + puncturePos P.baseModulus‖ + puncturePos P.baseModulus := by
        have := norm_sub_le (x + puncturePos P.baseModulus) (puncturePos P.baseModulus : ℂ)
        simp only [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpun] at this
        exact this
      linarith
  have hx0 : x ≠ 0 := by intro e; rw [e] at hre; simp at hre
  refine ⟨hv0, hnp, hnm, hre, hsm, hx0, ?_⟩
  have hXv : 1 ≤ ‖localCoordAtOne (twistCoordOfLog P.baseModulus x)‖ := by
    apply one_le_norm_localCoordAtOne
    rcases le_or_gt (logNorm (twistCoordOfLog P.baseModulus x)) 0 with hs | hs
    · rw [abs_of_nonpos hs] at hT
      exact Or.inl (norm_le_of_logNorm_le_neg_hundred hv0 (by linarith))
    · rw [abs_of_pos hs] at hT
      exact Or.inr (le_norm_of_hundred_le_logNorm hv0 hT)
  have hprod := (H.analyticAt_twistCoordOfLog x hx2 hnm).2.2.2.2 hx0
  have hn := congrArg norm hprod
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at hn
  nlinarith [norm_nonneg (localCoordAtOne (exp x))]

theorem latticeReduce_eq_sub_of_norm_lt [Fact TwoArtanhHalfProperties] {l : ℝ} (hl : 4 ≤ l) {x : ℂ} {j k : ℤ} (h : ‖x - rectangularLatticePoint l j k‖ < 2) :
    latticeReduce l x = x - rectangularLatticePoint l j k := by
  obtain ⟨hj, hk⟩ := ((Fact.out : TwoArtanhHalfProperties).abs_re_le_abs_im_le_reduce l hl x).2.2 j k |>.2.2.2 h
  rw [latticeReduce, hj, hk]

theorem cuspDepth_le_two_abs_logNorm [Fact TwoArtanhHalfProperties] {P : LengthIndependentData} (hP : P.StandardHypotheses) {x : ℂ} {j k : ℤ} (h1 : ‖x - rectangularLatticePoint P.baseModulus j k‖ < 1) :
    P.cuspDepthOfData x ≤ 2 * |logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k))| ∧
      (P.constants.initialDepth + 1 ≤ 2 * |logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k))| → P.cuspDepthOfData x = 2 * |logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k))|) := by
  have hl := le_baseModulus hP
  have hr : latticeReduce P.baseModulus x = x - rectangularLatticePoint P.baseModulus j k := latticeReduce_eq_sub_of_norm_lt (by linarith) (by linarith)
  have := hP.cuspDepthProperties.cuspDepth_le_two_mul_abs_logNorm x (by rw [hr]; exact h1)
  rw [hr] at this
  exact ⟨this.1, fun h => this.2 (Or.inl h)⟩

theorem twistCoordOfLog_modulusChange [Fact PunctureEstimatesHold] {P : LengthIndependentData} (hP : P.StandardHypotheses) {x : ℂ} (hx : ‖x‖ < 1) (hT : 100 ≤ |logNorm (twistCoordOfLog P.baseModulus x)|)
    {l : ℝ} (hl : P.baseModulus ≤ l) : twistCoordOfLog l (P.modulusChange P.baseModulus l x) = twistCoordOfLog P.baseModulus x := by
  have h0 := le_baseModulus hP
  have hp := ne_punctures_and_norm_small_of_deep_cusp hP hx hT
  apply hP.modulusChangeSpec.twistCoordOfLog_map_of_deep P.baseModulus l (by linarith) (by linarith) x hx
  refine le_trans hp.2.2.2.2.2.2 (Real.exp_le_exp.mpr ?_)
  have : 0 < min P.baseModulus l := lt_min (by linarith) (by linarith)
  linarith

theorem twistCoordOfLog_twistedCoordinate [Fact PunctureEstimatesHold] {P : LengthIndependentData} (hP : P.StandardHypotheses) {x : ℂ} (hx : ‖x‖ < 1) (hT : 100 ≤ |logNorm (twistCoordOfLog P.baseModulus x)|)
    {l : ℝ} (hl : P.baseModulus ≤ l) (a : ℝ) : twistCoordOfLog l (P.twistedCoordinate l a x) = P.radialTwistMap a (twistCoordOfLog P.baseModulus x) := by
  have h0 := le_baseModulus hP
  rw [((hP.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate l a (by linarith) x).1 hx), twistCoordOfLog_modulusChange hP hx hT hl]

def punctureTwistAngle (v : ℂ) : ℝ := if logNorm v < 0 then π / 2 else -(π / 2)

theorem radialTwistMap_eq_mul_exp (P : LengthIndependentData) (a : ℝ) {v : ℂ} (h : 2 ≤ |logNorm v|) :
    P.radialTwistMap a v = v * exp (((a * punctureTwistAngle v : ℝ) : ℂ) * I) := by
  unfold LengthIndependentData.radialTwistMap punctureTwistAngle
  split_ifs with hs
  · rw [abs_of_neg hs] at h; rw [radialTwist_eq_pi_div_two_of_le P.twists (by linarith)]
  · rw [abs_of_nonneg (not_lt.mp hs)] at h; rw [radialTwist_eq_neg_pi_div_two_of_le P.twists h]

theorem norm_exp_ofReal_mul_I (r : ℝ) : ‖exp ((r : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I r

theorem latticeReduce_twistedCoordinate_eq_sub_latticePoint [Fact TwoArtanhHalfProperties] {P : LengthIndependentData} (hP : P.StandardHypotheses) {l a : ℝ} (hl : P.baseModulus ≤ l) {x : ℂ} {j k : ℤ}
    (h1 : ‖x - rectangularLatticePoint P.baseModulus j k‖ < 1) : latticeReduce l (P.twistedCoordinate l a x) = P.twistedCoordinate l a (x - rectangularLatticePoint P.baseModulus j k) := by
  have h0 := le_baseModulus hP
  rw [((hP.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint l a (by linarith) x 0 0).2.2.2.1), latticeReduce_eq_sub_of_norm_lt (by linarith) (by linarith)]

theorem norm_twistedCoordinate_lt_one {P : LengthIndependentData} (hP : P.StandardHypotheses) {l a : ℝ} (hl : P.baseModulus ≤ l) {x : ℂ} (h1 : ‖x‖ < 1) :
    ‖P.twistedCoordinate l a x‖ < 1 := by
  have h0 := le_baseModulus hP
  have := ((hP.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint l a (by linarith) x 0 0).2.2.2.2.2.2)
  simp [rectangularLatticePoint] at this
  exact this.mp h1

theorem cuspDepth_eq_and_density_eq_near_puncture [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] {P : LengthIndependentData} (hP : P.StandardHypotheses) {b2 : ℝ}
    (hb2 : ∀ t τ B, P.InScaleRange t → P.IsOccurringParam τ B → ∀ x ∈ P.densityDomain t, b2 ≤ P.cuspDepthOfData x →
      P.density t τ B x = cuspDensity P.constants (P.rampedModulus τ) t (latticeReduce (P.rampedModulus τ) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) x)))
    {t τ B : ℝ} (ht : P.InScaleRange t) (hD : P.IsOccurringParam τ B) {x : ℂ} {j k : ℤ} (hG : x ∈ P.densityDomain t)
    (h1 : ‖x - rectangularLatticePoint P.baseModulus j k‖ < 1) (hT : 100 + P.constants.initialDepth + |b2| < |logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k))|) :
    P.cuspDepthOfData x = 2 * |logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k))| ∧
    P.density t τ B x = selfInteractionTerm P.constants.lengthOffset t (P.cuspDepthOfData x) + 2 * logNorm (deriv (twistCoordOfLog (P.rampedModulus τ)) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2))
      (x - rectangularLatticePoint P.baseModulus j k)) / twistCoordOfLog (P.rampedModulus τ) (P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) (x - rectangularLatticePoint P.baseModulus j k))) := by
  have hs1 := hP.isAdmissible.twenty_le_initialDepth
  have hbe : P.cuspDepthOfData x = 2 * |logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k))| :=
    (cuspDepth_le_two_abs_logNorm hP h1).2 (by linarith [abs_nonneg b2])
  refine ⟨hbe, ?_⟩
  have hl : P.baseModulus ≤ P.rampedModulus τ := (hP.coordinateFamilySpec.contDiff_rampedModulus.2 τ).1
  have hU := hb2 t τ B ht hD x hG (by rw [hbe]; linarith [le_abs_self b2, abs_nonneg b2])
  rw [hU, latticeReduce_twistedCoordinate_eq_sub_latticePoint hP hl h1, cuspDensity]
  congr 3
  have hbw := (hP.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) (by linarith [le_baseModulus hP]) x).2.2
  rw [cuspDepth, latticeReduce_twistedCoordinate_eq_sub_latticePoint hP hl h1] at hbw
  split_ifs at hbw with hh
  · exact hbw
  · exfalso
    have : 0 < P.cuspDepthOfData x := by rw [hbe]; linarith [abs_nonneg b2]
    linarith

theorem complexCoordinate_eq_near_puncture {P : LengthIndependentData} (hP : P.StandardHypotheses) {τ B : ℝ} (hB : P.baseBound - 1 < B) {x : ℂ} {j k : ℤ}
    (h1 : ‖x - rectangularLatticePoint P.baseModulus j k‖ < 1) (hT : 2 < |logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k))|) :
    P.complexCoordinate τ B x = P.twistedCoordinate (P.rampedModulus τ) (1 - smoothStep (τ - 2)) (x - rectangularLatticePoint P.baseModulus j k) + (P.periodLatticePoint τ B j k +
      if 0 < (x - rectangularLatticePoint P.baseModulus j k).re then (((smoothStep (τ - 4) * B / 2 : ℝ)) : ℂ)
        else -(((smoothStep (τ - 4) * B / 2 : ℝ)) : ℂ) + ((LengthIndependentData.rotationAngle τ : ℝ) : ℂ) * I) := by
  have hd := (hP.coordinateFamilySpec.complexCoordinate_map_add_latticePoint τ B hB (x - rectangularLatticePoint P.baseModulus j k) j k).1
  rw [sub_add_cancel] at hd
  have hc := hP.coordinateFamilySpec.eq_translate_near_punctures τ B hB (x - rectangularLatticePoint P.baseModulus j k) h1 (Or.inl hT)
  rw [hd]
  split_ifs with hs
  · rw [(hc.1 hs).2]; ring
  · rw [(hc.2 (not_lt.mp hs)).2]; ring

end MonopoleEquations.NearPunctureCoordinates
