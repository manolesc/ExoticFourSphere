import MonopoleEquations.CuspNeckDensities.CuspDensityBelowModelPotential
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityMaxSubsolution
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.DensityPositivity
open MonopoleEquations.LatticeNeckDensityPositivity

variable {P : LengthIndependentData}

lemma re_ne_zero_of_lt_abs_logNorm (h : EndRegionHypotheses P) {w : ℂ} (hw : ‖w‖ < 1) (hp : w ≠ (P.basePuncture : ℂ)) (hm : w ≠ -(P.basePuncture : ℂ))
    (hl : 10 < |logNorm (twistCoordOfLog P.baseModulus w)|) : w.re ≠ 0 := by
  have hpa := h.punctureEstimatesHold P.baseModulus (by linarith [baseModulus_ge h])
  obtain ⟨hc1, hc2⟩ := hpa.abs_logNorm_sub_le_three w (by linarith) hp hm
  obtain ⟨hs0, hs0e, -⟩ := basePuncture_bounds h
  have hpos := hpa.puncturePos_bounds
  have e7 : Real.exp (-7) ≤ 1 / 8 := by
    have := Real.add_one_le_exp 7
    have h2 : Real.exp (-7) * Real.exp 7 = 1 := by rw [← Real.exp_add]; simp
    have := Real.exp_pos (-7)
    nlinarith
  have hE : Real.exp (-7 - 2 * P.baseModulus) = Real.exp (-7) * Real.exp (-(2 * P.baseModulus)) := by
    rw [← Real.exp_add]; ring_nf
  have hEp := Real.exp_pos (-(2 * P.baseModulus))
  have hs0' : P.basePuncture = puncturePos P.baseModulus := rfl
  rw [← hs0'] at hc1 hc2
  rcases le_or_gt (logNorm (twistCoordOfLog P.baseModulus w)) 0 with hneg | hpos'
  · rw [abs_of_nonpos hneg] at hl
    have h1 := hc1 (by linarith)
    rw [abs_le] at h1
    have h2 : logNorm (w - (P.basePuncture : ℂ)) ≤ -7 - 2 * P.baseModulus := by linarith [h1.1, h1.2]
    have h3 : ‖w - (P.basePuncture : ℂ)‖ ≤ Real.exp (-7 - 2 * P.baseModulus) := by
      rcases eq_or_lt_of_le (norm_nonneg (w - (P.basePuncture : ℂ))) with h0 | h0
      · rw [← h0]; positivity
      · exact (Real.log_le_iff_le_exp h0).1 h2
    have h4 : |(w - (P.basePuncture : ℂ)).re| ≤ ‖w - (P.basePuncture : ℂ)‖ := abs_re_le_norm _
    simp only [sub_re, ofReal_re] at h4
    rw [abs_le] at h4
    intro h0
    rw [hE] at h3
    have : Real.exp (-7) * Real.exp (-(2 * P.baseModulus)) ≤ 1 / 8 * Real.exp (-(2 * P.baseModulus)) :=
      mul_le_mul_of_nonneg_right e7 hEp.le
    rw [← hs0'] at hpos
    linarith [hpos.1]
  · rw [abs_of_pos hpos'] at hl
    have h1 := hc2 (by linarith)
    rw [abs_le] at h1
    have h2 : logNorm (w + (P.basePuncture : ℂ)) ≤ -7 - 2 * P.baseModulus := by linarith [h1.1, h1.2]
    have h3 : ‖w + (P.basePuncture : ℂ)‖ ≤ Real.exp (-7 - 2 * P.baseModulus) := by
      rcases eq_or_lt_of_le (norm_nonneg (w + (P.basePuncture : ℂ))) with h0 | h0
      · rw [← h0]; positivity
      · exact (Real.log_le_iff_le_exp h0).1 h2
    have h4 : |(w + (P.basePuncture : ℂ)).re| ≤ ‖w + (P.basePuncture : ℂ)‖ := abs_re_le_norm _
    simp only [add_re, ofReal_re] at h4
    rw [abs_le] at h4
    intro h0
    rw [hE] at h3
    have : Real.exp (-7) * Real.exp (-(2 * P.baseModulus)) ≤ 1 / 8 * Real.exp (-(2 * P.baseModulus)) :=
      mul_le_mul_of_nonneg_right e7 hEp.le
    rw [← hs0'] at hpos
    linarith [hpos.1]

lemma cuspDepth_eq_two_mul_abs_logNorm (h : EndRegionHypotheses P) {x : ℂ} (hx : x ∈ offPunctures P.baseModulus) (hb : P.cuspDepthThreshold < P.cuspDepthOfData x) :
    P.cuspDepthOfData x = 2 * |logNorm (twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus x))| := by
  have hbs := cuspDepthThreshold_pos h
  obtain ⟨hr, -⟩ := latticeReduce_eventually_eq_sub_latticePoint h hx (by linarith)
  have hs := constants_bounds h
  have hbsv : P.cuspDepthThreshold = P.constants.terminalDepth + 10 := rfl
  exact (h.standardHypotheses.cuspDepthProperties.cuspDepth_le_two_mul_abs_logNorm x (by linarith)).2 (Or.inr (by linarith))

lemma eventually_complexCoordinate_eq_add_const (h : EndRegionHypotheses P) {x : ℂ} (hx : x ∈ offPunctures P.baseModulus) (hb : P.cuspDepthThreshold < P.cuspDepthOfData x) :
    ∃ d : ℂ, ∀ᶠ y in 𝓝 x, P.complexCoordinate 6 P.baseBound y = y + d := by
  have hbs := cuspDepthThreshold_pos h
  obtain ⟨hr, hev⟩ := latticeReduce_eventually_eq_sub_latticePoint h hx (by linarith)
  set c := rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x) with hcdef
  have hwc : latticeReduce P.baseModulus x = x - c := rfl
  have hdeep := cuspDepth_eq_two_mul_abs_logNorm h hx hb
  have hs := constants_bounds h
  have hbsv : P.cuspDepthThreshold = P.constants.terminalDepth + 10 := rfl
  have hl10 : 10 < |logNorm (twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus x))| := by linarith
  have hS := hx
  simp only [offPunctures, mem_ofPred_eq] at hS
  have hwre := re_ne_zero_of_lt_abs_logNorm h (by linarith [hr]) hS.1 hS.2 hl10
  have hbc : ∀ᶠ y in 𝓝 x, 0 < P.cuspDepthOfData y :=
    (h.standardHypotheses.cuspDepthProperties.contDiffOn_cuspDepth.continuousOn.continuousAt ((isOpen_offPunctures h).mem_nhds hx)).eventually
      (lt_mem_nhds (by linarith : 0 < P.cuspDepthOfData x))
  have hrc : Continuous (fun y : ℂ => (y - c).re) := by fun_prop
  have e2 : smoothStep (6 - 2 : ℝ) = 1 := smoothStep_eq_one_of_one_le (by norm_num)
  have e4 : smoothStep (6 - 4 : ℝ) = 1 := smoothStep_eq_one_of_one_le (by norm_num)
  have hcu : ∀ y, y ∈ offPunctures P.baseModulus → latticeReduce P.baseModulus y = y - c → ‖y - c‖ < 1 / 2 → 0 < P.cuspDepthOfData y →
      (0 < (y - c).re → P.complexCoordinate 6 P.baseBound y = (y - c) + ((1 * P.baseBound / 2 : ℝ) : ℂ) + P.periodLatticePoint 6 P.baseBound (realLatticeIndex P.baseModulus x) (imagLatticeIndex x)) ∧
      ((y - c).re ≤ 0 → P.complexCoordinate 6 P.baseBound y = (y - c) - ((1 * P.baseBound / 2 : ℝ) : ℂ) + (LengthIndependentData.rotationAngle 6 : ℂ) * I +
        P.periodLatticePoint 6 P.baseBound (realLatticeIndex P.baseModulus x) (imagLatticeIndex x)) := by
    intro y hy hre hn hbe
    obtain ⟨-, -, h3⟩ := h.standardHypotheses.cuspDepthProperties.norm_latticeReduce_le_of_cuspDepth_ne_zero y hy hbe.ne'
    rw [hre] at h3
    have hcusp := h.standardHypotheses.coordinateFamilySpec.eq_translate_near_punctures 6 P.baseBound (by linarith) (y - c) (by linarith) (Or.inl (by linarith))
    have hdeck := (h.standardHypotheses.coordinateFamilySpec.complexCoordinate_map_add_latticePoint 6 P.baseBound (by linarith) (y - c) (realLatticeIndex P.baseModulus x) (imagLatticeIndex x)).1
    rw [sub_add_cancel] at hdeck
    rw [e2, e4, sub_self, rampedModulus_six h, twistedCoordinate_zero h] at hcusp
    exact ⟨fun hp => by rw [hdeck, (hcusp.1 hp).2], fun hp => by rw [hdeck, (hcusp.2 hp).2]⟩
  rcases lt_or_gt_of_ne hwre with hneg | hpos
  · have hsg : ∀ᶠ y in 𝓝 x, (y - c).re < 0 := (hrc.tendsto x).eventually (gt_mem_nhds (by rw [← hwc]; exact hneg))
    refine ⟨-c - ((1 * P.baseBound / 2 : ℝ) : ℂ) + (LengthIndependentData.rotationAngle 6 : ℂ) * I + P.periodLatticePoint 6 P.baseBound (realLatticeIndex P.baseModulus x) (imagLatticeIndex x), ?_⟩
    filter_upwards [hev, hbc, hsg] with y ⟨hy, hre, hn⟩ hbe hsy
    rw [(hcu y hy hre hn hbe).2 hsy.le]; ring
  · have hsg : ∀ᶠ y in 𝓝 x, 0 < (y - c).re := (hrc.tendsto x).eventually (lt_mem_nhds (by rw [← hwc]; exact hpos))
    refine ⟨-c + ((1 * P.baseBound / 2 : ℝ) : ℂ) + P.periodLatticePoint 6 P.baseBound (realLatticeIndex P.baseModulus x) (imagLatticeIndex x), ?_⟩
    filter_upwards [hev, hbc, hsg] with y ⟨hy, hre, hn⟩ hbe hsy
    rw [(hcu y hy hre hn hbe).1 hsy]; ring

lemma eventually_pointOverCoord_eq_add_const (h : EndRegionHypotheses P) {Y : ℂ} (hY : Y ∈ thickOffPunctures P) (hb : P.cuspDepthThreshold < cuspDepthInCoord P Y) :
    ∃ e : ℂ, ∀ᶠ y in 𝓝 Y, pointOverCoord P y = y + e := by
  obtain ⟨d, hd⟩ := eventually_complexCoordinate_eq_add_const h hY.2 hb
  have hx : P.complexCoordinate 6 P.baseBound (pointOverCoord P Y) = pointOverCoord P Y + d := hd.self_of_nhds
  refine ⟨((P.baseBound / 2 : ℝ) : ℂ) - d, ?_⟩
  have hc : Continuous (fun y : ℂ => y + (((P.baseBound / 2 : ℝ) : ℂ) - d)) := by fun_prop
  have hNY : pointOverCoord P Y = Y + (((P.baseBound / 2 : ℝ) : ℂ) - d) := by
    have := complexCoordinate_six_pointOverCoord h Y; rw [hx] at this; linear_combination this
  have ht : Tendsto (fun y : ℂ => y + (((P.baseBound / 2 : ℝ) : ℂ) - d)) (𝓝 Y) (𝓝 (pointOverCoord P Y)) := by
    rw [hNY]; exact hc.tendsto Y
  filter_upwards [ht.eventually hd] with y hy
  have := pointOverCoord_complexCoordinate_baseBound h (y + (((P.baseBound / 2 : ℝ) : ℂ) - d))
  rw [hy] at this
  have e2 : y + (((P.baseBound / 2 : ℝ) : ℂ) - d) + d - ((P.baseBound / 2 : ℝ) : ℂ) = y := by ring
  rw [e2] at this; exact this

lemma isSmoothNear_cuspDensityOver_and_traceSecondDeriv_pos (h : EndRegionHypotheses P) {t : ℝ} (ht : P.InScaleRange t) {Y : ℂ} (hY : Y ∈ thickOffPunctures P) (hb : P.cuspDepthThreshold < cuspDepthInCoord P Y)
    (ht1 : t * (P.constants.lengthOffset + cuspDepthInCoord P Y) < 1) : IsSmoothNear (cuspDensityOver P t) Y ∧ 0 < traceSecondDeriv (cuspDensityOver P t) Y := by
  have hbs := cuspDepthThreshold_pos h
  obtain ⟨hr, hev0⟩ := latticeReduce_eventually_eq_sub_latticePoint h hY.2 (show P.cuspDepthOfData (pointOverCoord P Y) ≠ 0 by have : cuspDepthInCoord P Y = P.cuspDepthOfData (pointOverCoord P Y) := rfl; linarith)
  have hev1 := ((contDiff_pointOverCoord h).continuous.tendsto Y).eventually hev0
  set c := rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus (pointOverCoord P Y)) (imagLatticeIndex (pointOverCoord P Y))
  have hc : latticeReduce P.baseModulus (pointOverCoord P Y) = pointOverCoord P Y - c := rfl
  obtain ⟨e, he⟩ := eventually_pointOverCoord_eq_add_const h hY hb
  obtain ⟨ha, hv, hd⟩ := analyticAt_twistCoordOfLog_and_ne_zero h hY c hc (by rw [← hc]; exact hr)
  have hdeep := cuspDepth_eq_two_mul_abs_logNorm h hY.2 hb
  rw [hc] at hdeep
  have hNY : pointOverCoord P Y = Y + e := he.self_of_nhds
  have hEq : (fun y => cuspDensity P.constants P.baseModulus t (y + (e - c))) =ᶠ[𝓝 Y] cuspDensityOver P t := by
    filter_upwards [he, hev1] with y hy1 hy2
    show cuspDensity P.constants P.baseModulus t (y + (e - c)) = cuspDensity P.constants P.baseModulus t (latticeReduce P.baseModulus (pointOverCoord P y))
    rw [hy2.2.1, hy1]; congr 1; ring
  have hw : Y + (e - c) = pointOverCoord P Y - c := by rw [hNY]; ring
  have hs := constants_bounds h
  have hbsv : P.cuspDepthThreshold = P.constants.terminalDepth + 10 := rfl
  have hbe' : cuspDepthInCoord P Y = P.cuspDepthOfData (pointOverCoord P Y) := rfl
  have h2 : |2 * logNorm (twistCoordOfLog P.baseModulus (pointOverCoord P Y - c))| = P.cuspDepthOfData (pointOverCoord P Y) := by
    rw [hdeep, abs_mul, abs_two]
  obtain ⟨hsm, hpos⟩ := isSmoothNear_and_traceSecondDeriv_cuspDensity_pos_of_abs h.traceSecondDerivRules h.profileProperties (c := P.constants) (l := P.baseModulus) (t := t) (w := pointOverCoord P Y - c)
    (by linarith) (by linarith) ha hv hd (by rw [h2]; linarith) ht.1 (by rw [h2]; rw [← hbe']; exact ht1)
  rw [← hw] at hsm hpos
  refine ⟨SmoothAt.congr_of_eventuallyEq (isSmoothNear_comp_add_const hsm) hEq, ?_⟩
  rw [← (h.traceSecondDerivRules.traceSecondDeriv_congr_of_eventuallyEq hEq).1, traceSecondDeriv_comp_add_const]
  exact hpos

end MonopoleEquations.CuspDensityMaxSubsolution
