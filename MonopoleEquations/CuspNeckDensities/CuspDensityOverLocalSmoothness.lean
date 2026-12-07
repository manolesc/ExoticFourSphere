import MonopoleEquations.CuspNeckDensities.CoordinateDomainsOpenAndSmooth
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityMaxSubsolution
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.DensityPositivity
open MonopoleEquations.LatticeNeckDensityPositivity

variable {P : LengthIndependentData}

lemma latticeReduce_eventually_eq_sub_latticePoint (h : EndRegionHypotheses P) {x : ℂ} (hx : x ∈ offPunctures P.baseModulus) (hb : P.cuspDepthOfData x ≠ 0) :
    ‖latticeReduce P.baseModulus x‖ ≤ 1 / 1000 ∧ ∀ᶠ y in 𝓝 x, y ∈ offPunctures P.baseModulus ∧
      latticeReduce P.baseModulus y = y - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x) ∧ ‖y - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x)‖ < 1 / 2 := by
  obtain ⟨h1, -, -⟩ := h.standardHypotheses.cuspDepthProperties.norm_latticeReduce_le_of_cuspDepth_ne_zero x hx hb
  have he := exp_neg_two_mul_baseModulus_le h
  have hr : ‖latticeReduce P.baseModulus x‖ ≤ 1 / 1000 := by linarith
  refine ⟨hr, ?_⟩
  set c := rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x)
  have hxc : x - c = latticeReduce P.baseModulus x := rfl
  have hct : Continuous (fun y => ‖y - c‖) := by fun_prop
  have hball : ∀ᶠ y in 𝓝 x, ‖y - c‖ < 1 / 2 :=
    (hct.tendsto x).eventually (gt_mem_nhds (by rw [hxc]; linarith))
  filter_upwards [hball, (isOpen_offPunctures h).mem_nhds hx] with y hy hys
  refine ⟨hys, ?_, hy⟩
  obtain ⟨-, -, hjk⟩ := h.arctanhProperties.abs_re_le_abs_im_le_reduce P.baseModulus (by linarith [baseModulus_ge h]) y
  obtain ⟨-, -, -, hnear⟩ := hjk (realLatticeIndex P.baseModulus x) (imagLatticeIndex x)
  obtain ⟨e1, e2⟩ := hnear (by linarith)
  unfold latticeReduce; rw [e1, e2]

lemma cuspDensityOver_eventually_eq (h : EndRegionHypotheses P) {Y : ℂ} (hY : Y ∈ thickOffPunctures P) (hb : cuspDepthInCoord P Y ≠ 0) :
    ∃ c : ℂ, latticeReduce P.baseModulus (pointOverCoord P Y) = pointOverCoord P Y - c ∧ ‖pointOverCoord P Y - c‖ ≤ 1 / 1000 ∧ ∀ᶠ y in 𝓝 Y, pointOverCoord P y ∈ offPunctures P.baseModulus ∧
      ‖pointOverCoord P y - c‖ < 1 / 2 ∧ ∀ t, cuspDensityOver P t y = selfInteractionTerm P.constants.lengthOffset t (P.cuspDepthOfData (pointOverCoord P y)) +
        2 * Real.log ‖deriv (twistCoordOfLog P.baseModulus) (pointOverCoord P y - c) / twistCoordOfLog P.baseModulus (pointOverCoord P y - c)‖ := by
  obtain ⟨hr, hev⟩ := latticeReduce_eventually_eq_sub_latticePoint h hY.2 hb
  refine ⟨rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus (pointOverCoord P Y)) (imagLatticeIndex (pointOverCoord P Y)), rfl, hr, ?_⟩
  filter_upwards [((contDiff_pointOverCoord h).continuous.tendsto Y).eventually hev] with y ⟨hs, hre, hn⟩
  refine ⟨hs, hn, fun t => ?_⟩
  have hbe : P.cuspDepthOfData (pointOverCoord P y) = P.constants.triangularEndDepthSum .horizontalNeg (conj (twistCoordOfLog P.baseModulus (pointOverCoord P y - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus (pointOverCoord P Y)) (imagLatticeIndex (pointOverCoord P Y))))) := by
    unfold LengthIndependentData.cuspDepthOfData cuspDepth; rw [hre, if_pos hn]
  unfold cuspDensityOver cuspDensity; rw [hre, hbe]; rfl

lemma analyticAt_twistCoordOfLog_and_ne_zero (h : EndRegionHypotheses P) {Y : ℂ} (hY : Y ∈ thickOffPunctures P) (c : ℂ) (hc : latticeReduce P.baseModulus (pointOverCoord P Y) = pointOverCoord P Y - c)
    (hn : ‖pointOverCoord P Y - c‖ ≤ 1 / 1000) : AnalyticAt ℂ (twistCoordOfLog P.baseModulus) (pointOverCoord P Y - c) ∧ twistCoordOfLog P.baseModulus (pointOverCoord P Y - c) ≠ 0 ∧
      deriv (twistCoordOfLog P.baseModulus) (pointOverCoord P Y - c) ≠ 0 := by
  have hS := hY.2
  simp only [offPunctures, mem_ofPred_eq] at hS
  rw [hc] at hS
  obtain ⟨ha, hd, -, hz, -⟩ := (h.punctureEstimatesHold P.baseModulus (by linarith [baseModulus_ge h])).analyticAt_twistCoordOfLog (pointOverCoord P Y - c) (by linarith) hS.2
  exact ⟨ha, fun e => hS.1 (hz.1 e), hd⟩

lemma contDiffAt_cuspDensityOver (h : EndRegionHypotheses P) {q : (ℝ × ℝ) × ℂ} (hq : q ∈ parameterDomain P) (hb : cuspDepthInCoord P q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => cuspDensityOver P q.1.2 q.2) q := by
  obtain ⟨-, -, hY, ht0⟩ := hq
  have ht : |q.1.2| * (P.constants.lengthOffset + P.cuspDepthOfData (pointOverCoord P q.2)) < 1 := ht0
  obtain ⟨c, hc, hn, hev⟩ := cuspDensityOver_eventually_eq h hY hb
  obtain ⟨ha, hv, hd⟩ := analyticAt_twistCoordOfLog_and_ne_zero h hY c hc hn
  have hA := (constants_bounds h).2.1
  have hbe0 := h.standardHypotheses.cuspDepthProperties.cuspDepth_nonneg (pointOverCoord P q.2)
  have hj := h.profileProperties.isSmoothNear_jointly P.constants.lengthOffset (by linarith) (q.1.2, P.cuspDepthOfData (pointOverCoord P q.2)) (by simp; linarith)
    (by simp only; rw [abs_mul, abs_of_pos (by linarith : 0 < P.constants.lengthOffset)]
        nlinarith [abs_nonneg q.1.2, mul_le_mul_of_nonneg_left (by linarith : P.constants.lengthOffset ≤ P.constants.lengthOffset + P.cuspDepthOfData (pointOverCoord P q.2))
          (abs_nonneg q.1.2)])
    (by simp only; rw [abs_mul, abs_of_pos (by linarith : 0 < P.constants.lengthOffset + P.cuspDepthOfData (pointOverCoord P q.2))]; exact ht)
  have hbeN : ContDiffAt ℝ ∞ (fun y => P.cuspDepthOfData (pointOverCoord P y)) q.2 :=
    (h.standardHypotheses.cuspDepthProperties.contDiffOn_cuspDepth.contDiffAt ((isOpen_offPunctures h).mem_nhds hY.2)).comp q.2 (contDiff_pointOverCoord h).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => selfInteractionTerm P.constants.lengthOffset q.1.2 (P.cuspDepthOfData (pointOverCoord P q.2))) q :=
    (SmoothAt.contDiffAt hj.1).comp q (f := fun q : (ℝ × ℝ) × ℂ => (q.1.2, P.cuspDepthOfData (pointOverCoord P q.2)))
      ((contDiffAt_snd.comp q contDiffAt_fst).prodMk (hbeN.comp q contDiffAt_snd))
  have hkA : AnalyticAt ℂ (fun y => deriv (twistCoordOfLog P.baseModulus) y / twistCoordOfLog P.baseModulus y) (pointOverCoord P q.2 - c) := ha.deriv.div ha hv
  have hk := (h.traceSecondDerivRules.traceSecondDeriv_log_norm hkA (div_ne_zero hd hv)).1
  have h2 : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℂ =>
      Real.log ‖deriv (twistCoordOfLog P.baseModulus) (pointOverCoord P q.2 - c) / twistCoordOfLog P.baseModulus (pointOverCoord P q.2 - c)‖) q :=
    (SmoothAt.contDiffAt hk).comp q (f := fun q : (ℝ × ℝ) × ℂ => pointOverCoord P q.2 - c)
      (((contDiff_pointOverCoord h).contDiffAt.comp q contDiffAt_snd).sub contDiffAt_const)
  have hev' : ∀ᶠ q' in 𝓝 q, cuspDensityOver P q'.1.2 q'.2 = selfInteractionTerm P.constants.lengthOffset q'.1.2 (P.cuspDepthOfData (pointOverCoord P q'.2)) +
      2 * Real.log ‖deriv (twistCoordOfLog P.baseModulus) (pointOverCoord P q'.2 - c) / twistCoordOfLog P.baseModulus (pointOverCoord P q'.2 - c)‖ := by
    filter_upwards [(continuous_snd.tendsto q).eventually hev] with q' hq'
    exact hq'.2.2 _
  exact (h1.add (contDiffAt_const.mul h2)).congr_of_eventuallyEq hev'

end MonopoleEquations.CuspDensityMaxSubsolution
