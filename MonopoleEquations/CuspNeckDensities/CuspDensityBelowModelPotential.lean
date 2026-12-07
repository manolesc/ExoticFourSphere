import MonopoleEquations.CuspNeckDensities.TerminalDepthCompactness
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityMaxSubsolution
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.DensityPositivity
open MonopoleEquations.LatticeNeckDensityPositivity

variable {P : LengthIndependentData}

lemma cuspDepthThreshold_pos (h : EndRegionHypotheses P) : 0 < P.cuspDepthThreshold := by unfold LengthIndependentData.cuspDepthThreshold; have := constants_bounds h; linarith

lemma cuspDensityOver_le (h : EndRegionHypotheses P) {q : (ℝ × ℝ) × ℂ} (hq : q ∈ parameterDomain P) (hb : cuspDepthInCoord P q.2 = P.cuspDepthThreshold) :
    cuspDensityOver P q.1.2 q.2 ≤ 2 * regularizedProfileBound + 2 * harmonicPartBound P.constants P.baseModulus := by
  obtain ⟨-, ht, hY, -⟩ := hq
  set x := pointOverCoord P q.2
  have hbx : P.cuspDepthOfData x = P.cuspDepthThreshold := hb
  have hne : P.cuspDepthOfData x ≠ 0 := by rw [hbx]; exact (cuspDepthThreshold_pos h).ne'
  obtain ⟨hr, -⟩ := latticeReduce_eventually_eq_sub_latticePoint h hY.2 hne
  have hlt : P.constants.triangularEndDepthSum .horizontalNeg (conj (twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus x))) = P.cuspDepthThreshold := by
    rw [← hbx]; unfold LengthIndependentData.cuspDepthOfData cuspDepth; rw [if_pos (by linarith)]
  have hK : latticeReduce P.baseModulus x ∈ terminalDepthLevelSet P.constants P.baseModulus := by
    obtain ⟨h1, h2, -⟩ := h.arctanhProperties.abs_re_le_abs_im_le_reduce P.baseModulus (by linarith [baseModulus_ge h]) x
    refine ⟨(latticeReduce_mem_offPunctures_iff h x).2 hY.2, h1, h2, ?_⟩
    show P.cuspDepthOfData (latticeReduce P.baseModulus x) = P.cuspDepthThreshold
    rw [cuspDepth_latticeReduce h, hbx]
  have h1 := selfInteractionTerm_le h ht
  have h2 := logNorm_deriv_div_le_harmonicPartBound h hK
  unfold cuspDensityOver cuspDensity
  rw [hlt]
  unfold logNorm at h2 ⊢
  linarith

lemma logPoleBump_nonneg {ψ : ℝ → ℝ} (hψ : IsSmoothConvexRamp ψ) (R : ℝ) (z : ℂ) : 0 ≤ logPoleBump ψ R z := by
  unfold logPoleBump
  rcases le_total (Real.log R - Real.log ‖z‖) 0 with h1 | h1
  · rw [hψ.eq_zero_of_nonpos _ h1]
  · exact (hψ.nonneg_and_le_self _ h1).1

lemma massConst_sub_le_modelPotential (h : EndRegionHypotheses P) (τ' : ℝ) {Y : ℂ} (hY : Y ∈ P.thickStrip 4) : P.massConst - 2 * Real.log (twoLogCosecantArgBound P) ≤ modelPotential P τ' Y := by
  obtain ⟨hss, ha1, ha2, -⟩ := smoothing_add_sliceParam_mem_bounds h hY
  have hU : 0 ≤ latticeSumInCoord P Y := by
    unfold latticeSumInCoord latticeBumpSum
    exact finsum_nonneg fun m => add_nonneg (logPoleBump_nonneg h.standardHypotheses.isAdmissible.isSmoothConvexRamp _ _) (logPoleBump_nonneg h.standardHypotheses.isAdmissible.isSmoothConvexRamp _ _)
  have hsinc : Real.log (Real.sinc (π * τ' * (P.smoothing (Y.re - P.halfBaseModulus / 2) + P.sliceParam))) ≤ 0 := by
    rw [← Real.log_abs]; exact Real.log_nonpos (abs_nonneg _) (Real.abs_sinc_le_one _)
  have hlog := Real.log_le_log (by linarith) ha2
  unfold modelPotential twoLogCosecantProfile
  linarith

lemma cuspDensityOver_add_one_lt_modelPotential (h : EndRegionHypotheses P) {q : (ℝ × ℝ) × ℂ} (hq : q ∈ parameterDomain P) (hb : cuspDepthInCoord P q.2 = P.cuspDepthThreshold) :
    cuspDensityOver P q.1.2 q.2 + 1 < modelPotential P q.1.1 q.2 := by
  have h1 := cuspDensityOver_le h hq hb
  have h2 := massConst_sub_le_modelPotential h q.1.1 hq.2.2.1.1
  have h3 := h.bound_le_massConst
  linarith

lemma regularizedMax_eq_right_of_one_le_sub {ρ : ℝ → ℝ} (hρ : IsSmoothPositivePart ρ) {x y : ℝ} (h : 1 ≤ y - x) : regularizedMax ρ x y = y := by
  simp [regularizedMax, hρ.eq_self_of_one_le _ h]

lemma contDiffOn_maxWithCuspDensity (h : EndRegionHypotheses P) : ContDiffOn ℝ ∞ (maxWithCuspDensity P) (parameterDomain P) := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  have hbc : ContinuousAt (fun q : (ℝ × ℝ) × ℂ => cuspDepthInCoord P q.2) q :=
    ((contDiffOn_cuspDepthInCoord h).continuousOn.continuousAt ((isOpen_thickOffPunctures h).mem_nhds hq.2.2.1)).comp continuousAt_snd
  have hg := contDiffAt_modelPotential h hq
  have hbs := cuspDepthThreshold_pos h
  rcases lt_trichotomy (cuspDepthInCoord P q.2) P.cuspDepthThreshold with hlt | heq | hgt
  · have hev : ∀ᶠ q' in 𝓝 q, cuspDepthInCoord P q'.2 < P.cuspDepthThreshold := hbc.eventually (gt_mem_nhds hlt)
    apply hg.congr_of_eventuallyEq
    filter_upwards [hev] with q' h'
    simp only [maxWithCuspDensity, if_neg (not_lt.2 h'.le)]
  · have hu := contDiffAt_cuspDensityOver h hq (by rw [heq]; exact hbs.ne')
    have hk := cuspDensityOver_add_one_lt_modelPotential h hq heq
    have hc : ContinuousAt (fun q : (ℝ × ℝ) × ℂ => modelPotential P q.1.1 q.2 - cuspDensityOver P q.1.2 q.2) q :=
      hg.continuousAt.sub hu.continuousAt
    have hev : ∀ᶠ q' in 𝓝 q, 1 < modelPotential P q'.1.1 q'.2 - cuspDensityOver P q'.1.2 q'.2 :=
      hc.eventually (lt_mem_nhds (by simp only; linarith))
    apply hg.congr_of_eventuallyEq
    filter_upwards [hev] with q' h'
    simp only [maxWithCuspDensity]
    split_ifs
    · exact regularizedMax_eq_right_of_one_le_sub h.standardHypotheses.isAdmissible.isSmoothPositivePart h'.le
    · rfl
  · have hu := contDiffAt_cuspDensityOver h hq (by linarith)
    have hev : ∀ᶠ q' in 𝓝 q, P.cuspDepthThreshold < cuspDepthInCoord P q'.2 := hbc.eventually (lt_mem_nhds hgt)
    have hr : ContDiffAt ℝ ∞ (fun q : (ℝ × ℝ) × ℂ => regularizedMax P.cutoff (cuspDensityOver P q.1.2 q.2) (modelPotential P q.1.1 q.2)) q := by
      unfold regularizedMax
      exact hu.add (h.standardHypotheses.isAdmissible.isSmoothPositivePart.contDiff.contDiffAt.comp q (hg.sub hu))
    apply hr.congr_of_eventuallyEq
    filter_upwards [hev] with q' h'
    simp only [maxWithCuspDensity, if_pos h']

end MonopoleEquations.CuspDensityMaxSubsolution
