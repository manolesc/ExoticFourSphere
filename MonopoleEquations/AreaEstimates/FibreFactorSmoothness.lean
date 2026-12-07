import MonopoleEquations.AreaEstimates.NeighbourDepthBounds
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.ThickPuncturedDiscCharts
noncomputable section
namespace MonopoleEquations.BasePotentialConjSmoothness

variable {P : LengthIndependentData} {b : ℝ}

def componentInConformalCoordinate (P : LengthIndependentData) (v : ℂ) : ℂ := ((Real.exp (-smoothRamp P.constants.initialDepth (2 * logNorm v) / 2) : ℝ) : ℂ) * conj (unitVector (cutoffOneSubAtThreePoints (conj v)⁻¹)) *
  exp ((P.twists.radialTwist (logNorm v) / 2 : ℝ) * I)

lemma contDiffAt_componentInConformalCoordinate_comp {h : ℂ → ℂ} {x : ℂ} (hv : ContDiffAt ℝ ∞ h x) (hv0 : h x ≠ 0) (hv1 : h x ≠ 1) :
    ContDiffAt ℝ ∞ (fun y => componentInConformalCoordinate P (h y)) x ∧ componentInConformalCoordinate P (h x) ≠ 0 := by
  have hc : ContDiffAt ℝ ∞ (fun y => conj (h y)) x := Complex.conjCLE.contDiff.contDiffAt.comp x hv
  have hc0 : conj (h x) ≠ 0 := by simpa using hv0
  have hu0 : (conj (h x))⁻¹ ≠ 0 := inv_ne_zero hc0
  have hu1 : (conj (h x))⁻¹ ≠ 1 := by
    intro e; apply hv1
    have : conj (h x) = 1 := by rw [← inv_inv (conj _), e, inv_one]
    simpa using congrArg conj this
  have hpp := MonopoleEquations.CutoffProfile.cutoffOneSub_ne_zero _ hu0 hu1
  have h1 := MonopoleEquations.LatticeFibreFactor.contDiffAt_exp_neg_smoothRamp_logNorm P.constants.initialDepth hv hv0
  have h2a : ContDiffAt ℝ ∞ (fun y => cutoffOneSubAtThreePoints (conj (h y))⁻¹) x :=
    ContDiffAt.comp (g := cutoffOneSubAtThreePoints) x (MonopoleEquations.CutoffProfile.contDiffAt_cutoffOneSub _ hu0) (hc.inv hc0)
  have h2b : ContDiffAt ℝ ∞ (fun y => unitVector (cutoffOneSubAtThreePoints (conj (h y))⁻¹)) x :=
    ContDiffAt.comp (g := unitVector) x (MonopoleEquations.LatticeFibreFactor.contDiffAt_unitVector hpp) h2a
  have h2 : ContDiffAt ℝ ∞ (fun y => conj (unitVector (cutoffOneSubAtThreePoints (conj (h y))⁻¹))) x :=
    Complex.conjCLE.contDiff.contDiffAt.comp x h2b
  have h3 : ContDiffAt ℝ ∞ (fun y => exp ((P.twists.radialTwist (logNorm (h y)) / 2 : ℝ) * I)) x :=
    ((MonopoleEquations.LatticeFibreFactor.contDiffAt_ofReal_comp (((P.twists.contDiff_radialTwist.contDiffAt.comp x ((MonopoleEquations.LatticeFibreFactor.contDiffAt_logNorm hv0).comp x hv))).div_const _)).mul
      contDiffAt_const).cexp
  refine ⟨(h1.mul h2).mul h3, ?_⟩
  unfold componentInConformalCoordinate
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (exp_ne_zero _)
  · exact_mod_cast (Real.exp_pos _).ne'
  · simpa using MonopoleEquations.LatticeFibreFactor.unitVector_ne_zero hpp

lemma contDiffAt_radialTwistMap {y : ℂ} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (P.radialTwistMap (-1)) y := by
  show ContDiffAt ℝ ∞ (fun v : ℂ => v * exp (((-1) * P.twists.radialTwist (logNorm v) : ℝ) * I)) y
  exact contDiffAt_id.mul ((MonopoleEquations.LatticeFibreFactor.contDiffAt_ofReal_comp (contDiffAt_const.mul
    (P.twists.contDiff_radialTwist.contDiffAt.comp y (MonopoleEquations.LatticeFibreFactor.contDiffAt_logNorm hy)))).mul contDiffAt_const).cexp

lemma norm_radialTwistMap (v : ℂ) : ‖P.radialTwistMap (-1) v‖ = ‖v‖ := by
  simp [LengthIndependentData.radialTwistMap, Complex.norm_exp]

lemma twistCoordOfLog_untwistedLogCoord_eq_radialTwistMap (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) {y : ℂ} (hy : y ∈ openCentreNhd P b) :
    P.radialTwistMap (-1) y ≠ 0 ∧ P.radialTwistMap (-1) y ≠ 1 ∧ twistCoordOfLog P.baseModulus (untwistedLogCoord P y) = P.radialTwistMap (-1) y := by
  obtain ⟨y0, y1, -, -, h3⟩ := bounds_of_mem_openCentreNhd hy
  obtain ⟨hs1, hA, hs3, hl⟩ := constants_le_of_standardHypotheses hs
  have hl10 : 10 < P.baseModulus := by linarith
  set v := P.radialTwistMap (-1) y with hv
  have hn : ‖v‖ = ‖y‖ := norm_radialTwistMap y
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 y0
  have hvne : v ≠ 0 := by intro e; rw [e, norm_zero] at hn; exact y0 (norm_eq_zero.1 hn.symm)
  have hE1 : Real.exp (-(2 * P.baseModulus)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  have hd1 := Real.exp_neg_one_lt_d9
  have hd2 := Real.exp_one_gt_d9
  have hE0 := Real.exp_pos (-(2 * P.baseModulus))
  have key : v ≠ 1 ∧ (2 * Real.exp (-(2 * P.baseModulus)) < ‖localCoordAtOne v‖ ∨ v = -1) := by
    by_cases hb : |logNorm y| ≤ 1
    · have : v = y := by rw [hv]; simp [LengthIndependentData.radialTwistMap, P.twists.radialTwist_eq_zero _ hb]
      rw [this]; refine ⟨y1, ?_⟩
      by_cases hm : y = -1
      · exact Or.inr hm
      · left
        have hp : 0 < ‖y + 1‖ := norm_pos_iff.2 (by intro e; apply hm; linear_combination e)
        rw [norm_localCoordAtOne, lt_div_iff₀ hp]
        have e2 : 2 * Real.exp (-(2 * P.baseModulus)) < Real.exp (-(P.thickRadius + 1)) := by
          have : Real.exp 1 * Real.exp (-(2 * P.baseModulus)) ≤ Real.exp (-(P.thickRadius + 1)) := by
            rw [← Real.exp_add]; apply Real.exp_le_exp.2; unfold LengthIndependentData.thickRadius; linarith
          nlinarith
        nlinarith
    · have hr : ‖y‖ < 0.3678794412 ∨ 2.7182818283 < ‖y‖ := by
        rcases lt_or_gt_of_ne (show |logNorm y| ≠ 1 by intro e; exact hb e.le) with h | h
        · exact absurd h.le hb
        · rcases le_or_gt (logNorm y) 0 with h0 | h0
          · left
            rw [abs_of_nonpos h0] at h
            have : ‖y‖ < Real.exp (-1) := by
              rw [← Real.log_lt_iff_lt_exp hy0]; unfold logNorm at h; linarith
            linarith
          · right
            rw [abs_of_pos h0] at h
            have : Real.exp 1 < ‖y‖ := by
              rw [← Real.lt_log_iff_exp_lt hy0]; unfold logNorm at h; linarith
            linarith
      rw [← hn] at hr
      have hv1 : v ≠ 1 := by intro e; rw [e, norm_one] at hr; norm_num at hr
      refine ⟨hv1, Or.inl ?_⟩
      have hvm : v + 1 ≠ 0 := by
        intro e; rw [show v = -1 by linear_combination e, norm_neg, norm_one] at hr; norm_num at hr
      have hp : 0 < ‖v + 1‖ := norm_pos_iff.2 hvm
      have hpl : ‖v + 1‖ ≤ ‖v‖ + 1 := by simpa using norm_add_le v 1
      have hm1 : ‖v‖ - 1 ≤ ‖v - 1‖ := by simpa using norm_sub_norm_le v 1
      have hm2 : 1 - ‖v‖ ≤ ‖v - 1‖ := by rw [norm_sub_rev]; simpa using norm_sub_norm_le 1 v
      rw [norm_localCoordAtOne, lt_div_iff₀ hp]
      have hq : 2 * Real.exp (-(2 * P.baseModulus)) * ‖v + 1‖ ≤ 2 * Real.exp (-(2 * P.baseModulus)) * (‖v‖ + 1) :=
        mul_le_mul_of_nonneg_left hpl (by linarith)
      rcases hr with hr | hr <;> nlinarith [norm_nonneg v]
  obtain ⟨W, hW1, hW2, hW3⟩ := (hpun P.baseModulus hl10).exists_twistCoordOfLog_eq v key.2 key.1
  refine ⟨hvne, key.1, ?_⟩
  show twistCoordOfLog P.baseModulus (Function.invFunOn (twistCoordOfLog P.baseModulus) (puncturedDisc P.baseModulus) v) = v
  exact Function.invFunOn_eq ⟨W, ⟨by linarith, hW2⟩, hW3⟩

lemma fibreFactorOfCentre_eq (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) {y : ℂ} (hy : y ∈ openCentreNhd P b) : MonopoleEquations.ThickPuncturedDiscCharts.fibreFactorOfCentre P y = componentInConformalCoordinate P (P.radialTwistMap (-1) y) := by
  have h := (twistCoordOfLog_untwistedLogCoord_eq_radialTwistMap hs hpun hy).2.2
  have hz : rectangularLatticePoint P.baseModulus 0 0 = 0 := by simp [rectangularLatticePoint]
  unfold MonopoleEquations.ThickPuncturedDiscCharts.fibreFactorOfCentre componentInConformalCoordinate
  rw [MonopoleEquations.LatticeFibreFactor.fibreFactorHorizontalNeg_eq, hz, sub_zero, h]

lemma contDiffAt_fibreFactorOfCentre (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) {y : ℂ} (hy : y ∈ openCentreNhd P b) : ContDiffAt ℝ ∞ (MonopoleEquations.ThickPuncturedDiscCharts.fibreFactorOfCentre P) y ∧ MonopoleEquations.ThickPuncturedDiscCharts.fibreFactorOfCentre P y ≠ 0 := by
  obtain ⟨y0, -⟩ := bounds_of_mem_openCentreNhd hy
  obtain ⟨hvne, hvtwist, -⟩ := twistCoordOfLog_untwistedLogCoord_eq_radialTwistMap hs hpun hy
  obtain ⟨h1, h2⟩ := contDiffAt_componentInConformalCoordinate_comp (P := P) (contDiffAt_radialTwistMap (P := P) y0) hvne hvtwist
  refine ⟨h1.congr_of_eventuallyEq ?_, by rw [fibreFactorOfCentre_eq hs hpun hy]; exact h2⟩
  filter_upwards [(isOpen_openCentreNhd P b).mem_nhds hy] with z hz using fibreFactorOfCentre_eq hs hpun hz

lemma contDiffAt_log_norm_fibreFactorOfCentre (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) {y : ℂ} (hy : y ∈ openCentreNhd P b) :
    ContDiffAt ℝ ∞ (fun y => Real.log ‖MonopoleEquations.ThickPuncturedDiscCharts.fibreFactorOfCentre P y‖) y := by
  obtain ⟨h1, h2⟩ := contDiffAt_fibreFactorOfCentre hs hpun hy
  exact (Real.contDiffAt_log.2 (norm_ne_zero_iff.2 h2)).comp y ((contDiffAt_norm ℝ h2).comp y h1)

lemma triangularEndDepthSum_horizontalNeg_eq (c : ConstantChoice) (w : ℂ) : c.triangularEndDepthSum .horizontalNeg w = c.neighbourDepth .horizontalNeg 0 w + c.neighbourDepth .horizontalNeg 1 w := by
  simp [ConstantChoice.triangularEndDepthSum, Fin.sum_univ_three, cornerInTriangle]

lemma contDiffAt_endDepthSumConj (hs : P.StandardHypotheses) {y : ℂ} (hy : y ∈ openCentreNhd P b) : ContDiffAt ℝ ∞ (endDepthSumConj P.constants) y := by
  obtain ⟨y0, y1, -⟩ := bounds_of_mem_openCentreNhd hy
  have hc := MonopoleEquations.PeriodicInitialDensity.admissibleConstants_of_isAdmissible P hs.isAdmissible
  have w0 : conj y ≠ 0 := by simpa using y0
  have w1 : conj y ≠ 1 := by intro e; apply y1; simpa using congrArg conj e
  have e : endDepthSumConj P.constants = fun y => P.constants.neighbourDepth .horizontalNeg 0 (conj y) + P.constants.neighbourDepth .horizontalNeg 1 (conj y) := funext fun y => triangularEndDepthSum_horizontalNeg_eq _ _
  rw [e]
  have hcj : ContDiffAt ℝ ∞ (fun y : ℂ => conj y) y := Complex.conjCLE.contDiff.contDiffAt
  exact ((MonopoleEquations.PeriodicInitialDensity.contDiffAt_neighbourDepth hc rfl 0 w0 w1).comp y hcj).add ((MonopoleEquations.PeriodicInitialDensity.contDiffAt_neighbourDepth hc rfl 1 w0 w1).comp y hcj)

lemma contDiffAt_logShiftedDepthSum (hs : P.StandardHypotheses) {q : (ℝ × ℝ) × ℂ} (hy : q.2 ∈ openCentreNhd P b) : ContDiffAt ℝ ∞ (logShiftedDepthSum P) q := by
  have hc := MonopoleEquations.PeriodicInitialDensity.admissibleConstants_of_isAdmissible P hs.isAdmissible
  have hpos : 0 < P.constants.lengthOffset + endDepthSumConj P.constants q.2 := by
    have := MonopoleEquations.PeriodicInitialDensity.neighbourDepth_nonneg hc .horizontalNeg 0 (conj q.2)
    have := MonopoleEquations.PeriodicInitialDensity.neighbourDepth_nonneg hc .horizontalNeg 1 (conj q.2)
    have := hc.one_le_lengthOffset
    unfold endDepthSumConj; rw [triangularEndDepthSum_horizontalNeg_eq]; linarith
  exact (Real.contDiffAt_log.2 hpos.ne').comp q (contDiffAt_const.add ((contDiffAt_endDepthSumConj hs hy).comp q contDiffAt_snd))

lemma contDiffAt_basePotentialConj (hs : P.StandardHypotheses) (hprof : ProfileFunctionProperties) {q : (ℝ × ℝ) × ℂ} (hq : q ∈ openDomain P b) : ContDiffAt ℝ ∞ (basePotentialConj P.constants) q := by
  obtain ⟨⟨h1, h2, h3⟩, hy⟩ := hq
  obtain ⟨y0, y1, -⟩ := bounds_of_mem_openCentreNhd hy
  have hc := MonopoleEquations.PeriodicInitialDensity.admissibleConstants_of_isAdmissible P hs.isAdmissible
  have w0 : conj q.2 ≠ 0 := by simpa using y0
  have w1 : conj q.2 ≠ 1 := by intro e; apply y1; simpa using congrArg conj e
  obtain ⟨l0, l1⟩ := neighbourDepth_zero_one_conj_le_of_mem hs hy
  have l2 := neighbourDepth_two_conj_le_thickRadius_add_one hs hy
  have n0 := MonopoleEquations.PeriodicInitialDensity.neighbourDepth_nonneg hc .horizontalNeg 0 (conj q.2)
  have n1 := MonopoleEquations.PeriodicInitialDensity.neighbourDepth_nonneg hc .horizontalNeg 1 (conj q.2)
  have n2 := MonopoleEquations.PeriodicInitialDensity.neighbourDepth_nonneg hc .horizontalNeg 2 (conj q.2)
  have hm : (0 : ℝ) ≤ max b (P.constants.initialDepth + 1) + 4 := by have := le_max_right b (P.constants.initialDepth + 1); linarith [hc.twenty_le_initialDepth]
  have t0 := abs_mul_lengthOffset_add_lt_one_of_le_max hs h1 h2 le_rfl hm
  have t1 := abs_mul_lengthOffset_add_lt_one_of_le_max hs h1 h2 n0 l0
  have t2 := abs_mul_lengthOffset_add_lt_one_of_le_max hs h1 h2 n1 l1
  have ha : (0 : ℝ) ≤ P.thickRadius + 1 := by unfold LengthIndependentData.thickRadius; linarith [hc.twenty_le_initialDepth, hc.initialDepth_add_two_le_terminalDepth]
  have t3 := abs_mul_lengthOffset_add_lt_one_of_le_thickRadius hs h3 le_rfl ha
  have hoff := abs_mul_lengthOffset_add_lt_one_of_le_thickRadius hs h3 n2 l2
  rw [add_zero] at t0 t3
  have e : basePotentialConj P.constants = fun q => MonopoleEquations.PeriodicInitialDensity.densityWithFreeParams P.constants (q.1.1, q.1.2, conj q.2) :=
    funext fun q => MonopoleEquations.PeriodicInitialDensity.basePotentialNeck_eq_densityWithFreeParams _ _ _ _
  rw [e]
  have hg : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => (q.1.1, q.1.2, conj q.2)) :=
    (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).prodMk
      (Complex.conjCLE.contDiff.comp contDiff_snd))
  exact (MonopoleEquations.PeriodicInitialDensity.contDiffAt_densityWithFreeParams hc hprof w0 w1 t0 t1 t2 t3 hoff).comp q hg.contDiffAt

end MonopoleEquations.BasePotentialConjSmoothness
