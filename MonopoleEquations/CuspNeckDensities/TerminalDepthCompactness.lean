import MonopoleEquations.CuspNeckDensities.CuspDensityOverLocalSmoothness
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityMaxSubsolution
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.DensityPositivity
open MonopoleEquations.LatticeNeckDensityPositivity

variable {P : LengthIndependentData}

lemma abs_regularizedLogSincProfile_le (h : EndRegionHypotheses P) {y : ℝ} (hy : |y| ≤ 1 / 2) : |regularizedLogSincProfile y| ≤ regularizedProfileBound := by
  have hc : ContinuousOn (fun y => |regularizedLogSincProfile y|) (Icc (-1 / 2 : ℝ) (1 / 2)) := by
    intro y hy
    have := h.profileProperties.regularizedProfile_isSmoothNear y ⟨by linarith [hy.1], by linarith [hy.2]⟩
    exact (SmoothAt.continuousAt this).abs.continuousWithinAt
  have hb := isCompact_Icc.bddAbove_image hc
  exact le_csSup hb (mem_image_of_mem _ (by rw [abs_le] at hy; exact ⟨by linarith [hy.1], hy.2⟩))

lemma selfInteractionTerm_le (h : EndRegionHypotheses P) {t : ℝ} (ht : |t| < 2 * scaleOfModulus P.constants P.baseModulus) : selfInteractionTerm P.constants.lengthOffset t P.cuspDepthThreshold ≤ 2 * regularizedProfileBound := by
  obtain ⟨hs1, hA, hs3, hl0, -⟩ := constants_bounds h
  have hbs : P.cuspDepthThreshold = P.constants.terminalDepth + 10 := rfl
  have hpos : 0 < 2 * P.baseModulus + 2 * P.constants.lengthOffset := by linarith
  have e : 2 * scaleOfModulus P.constants P.baseModulus = 2 / (2 * P.baseModulus + 2 * P.constants.lengthOffset) := by unfold scaleOfModulus; ring
  rw [e, lt_div_iff₀ hpos] at ht
  have ht0 := abs_nonneg t
  have h1 : |t * (P.constants.lengthOffset + P.cuspDepthThreshold)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (show 0 < P.constants.lengthOffset + P.cuspDepthThreshold by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (show P.constants.lengthOffset + P.cuspDepthThreshold ≤ (2 * P.baseModulus + 2 * P.constants.lengthOffset) / 4 by linarith) ht0]
  have h2 : |t * P.constants.lengthOffset| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (show 0 < P.constants.lengthOffset by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (show P.constants.lengthOffset ≤ (2 * P.baseModulus + 2 * P.constants.lengthOffset) / 4 by linarith) ht0]
  have h3 : 0 ≤ Real.log ((P.constants.lengthOffset + P.cuspDepthThreshold) / P.constants.lengthOffset) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  unfold selfInteractionTerm
  have := abs_regularizedLogSincProfile_le h h1; have := abs_regularizedLogSincProfile_le h h2
  linarith [le_abs_self (regularizedLogSincProfile (t * (P.constants.lengthOffset + P.cuspDepthThreshold))), neg_abs_le (regularizedLogSincProfile (t * P.constants.lengthOffset))]

lemma latticeReduce_mem_offPunctures_iff (h : EndRegionHypotheses P) (x : ℂ) : latticeReduce P.baseModulus x ∈ offPunctures P.baseModulus ↔ x ∈ offPunctures P.baseModulus := by
  have e : latticeReduce P.baseModulus x + rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x) = x := by simp [latticeReduce]
  have := ((h.punctureEstimatesHold P.baseModulus (by linarith [baseModulus_ge h])).isOpen_offPunctures_and_invariant.2 (latticeReduce P.baseModulus x) (realLatticeIndex P.baseModulus x) (imagLatticeIndex x)).1
  rw [e] at this; exact this.symm

lemma cuspDepth_latticeReduce (h : EndRegionHypotheses P) (x : ℂ) : P.cuspDepthOfData (latticeReduce P.baseModulus x) = P.cuspDepthOfData x := by
  have e : latticeReduce P.baseModulus x + rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x) = x := by simp [latticeReduce]
  have := h.standardHypotheses.cuspDepthProperties.cuspDepth_add_latticePoint (latticeReduce P.baseModulus x) (realLatticeIndex P.baseModulus x) (imagLatticeIndex x)
  rw [e] at this; exact this.symm

lemma isCompact_terminalDepthLevelSet (h : EndRegionHypotheses P) : IsCompact (terminalDepthLevelSet P.constants P.baseModulus) := by
  have hc := h.standardHypotheses.cuspDepthProperties.isCompact_cuspDepth_sublevel P.cuspDepthThreshold
  have hsub : {x ∈ offPunctures P.baseModulus | |x.re| ≤ P.baseModulus / 2 ∧ |x.im| ≤ π ∧ P.cuspDepthOfData x ≤ P.cuspDepthThreshold} ⊆ offPunctures P.baseModulus := fun x hx => hx.1
  have hcl := (h.standardHypotheses.cuspDepthProperties.contDiffOn_cuspDepth.continuousOn.mono hsub).preimage_isClosed_of_isClosed hc.isClosed
    (isClosed_singleton (x := P.cuspDepthThreshold))
  have e : terminalDepthLevelSet P.constants P.baseModulus = {x ∈ offPunctures P.baseModulus | |x.re| ≤ P.baseModulus / 2 ∧ |x.im| ≤ π ∧ P.cuspDepthOfData x ≤ P.cuspDepthThreshold} ∩
      P.cuspDepthOfData ⁻¹' {P.cuspDepthThreshold} := by
    ext x; constructor
    · intro hx
      obtain ⟨h1, h2, h3, h4⟩ := hx
      have h4' : P.cuspDepthOfData x = P.cuspDepthThreshold := h4
      exact ⟨⟨h1, h2, h3, le_of_eq h4'⟩, h4'⟩
    · intro hx
      obtain ⟨⟨h1, h2, h3, -⟩, h4⟩ := hx
      exact ⟨h1, h2, h3, h4⟩
  rw [e]
  exact hc.of_isClosed_subset hcl inter_subset_left

lemma latticeReduce_eq_self_and_norm_le_of_mem (h : EndRegionHypotheses P) {y : ℂ} (hy : y ∈ terminalDepthLevelSet P.constants P.baseModulus) : latticeReduce P.baseModulus y = y ∧ ‖y‖ ≤ 1 / 1000 := by
  obtain ⟨h1, h2, h3, h4⟩ := hy
  have hbs : 0 < P.cuspDepthThreshold := by unfold LengthIndependentData.cuspDepthThreshold; have := constants_bounds h; linarith
  have hb : P.cuspDepthOfData y ≠ 0 := by
    have : P.cuspDepthOfData y = P.cuspDepthThreshold := h4
    rw [this]; exact hbs.ne'
  obtain ⟨hr, -⟩ := latticeReduce_eventually_eq_sub_latticePoint h h1 hb
  have e : y = latticeReduce P.baseModulus y + rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus y) (imagLatticeIndex y) := by simp [latticeReduce]
  have hl := baseModulus_ge h
  have hre := abs_re_le_norm (latticeReduce P.baseModulus y)
  have him := abs_im_le_norm (latticeReduce P.baseModulus y)
  have hj : realLatticeIndex P.baseModulus y = 0 := by
    by_contra hj
    have ere : y.re = (latticeReduce P.baseModulus y).re + (realLatticeIndex P.baseModulus y : ℝ) * P.baseModulus := by
      conv_lhs => rw [e]
      simp [rectangularLatticePoint]
    have := le_abs_sub_int_mul_of_ne_zero (realLatticeIndex P.baseModulus y) hj (b := P.baseModulus) (a := y.re) (c := P.baseModulus / 4) (by linarith)
      (by linarith)
    rw [ere] at this
    have e2 : (latticeReduce P.baseModulus y).re + (realLatticeIndex P.baseModulus y : ℝ) * P.baseModulus - (realLatticeIndex P.baseModulus y : ℝ) * P.baseModulus = (latticeReduce P.baseModulus y).re := by ring
    rw [e2] at this; linarith
  have hk : imagLatticeIndex y = 0 := by
    by_contra hk
    have eim : y.im = (latticeReduce P.baseModulus y).im + (imagLatticeIndex y : ℝ) * (2 * π) := by
      conv_lhs => rw [e]
      simp [rectangularLatticePoint]
    have := le_abs_sub_int_mul_of_ne_zero (imagLatticeIndex y) hk (b := 2 * π) (a := y.im) (c := π / 2) (by positivity)
      (by linarith [Real.pi_pos])
    rw [eim] at this
    have e2 : (latticeReduce P.baseModulus y).im + (imagLatticeIndex y : ℝ) * (2 * π) - (imagLatticeIndex y : ℝ) * (2 * π) = (latticeReduce P.baseModulus y).im := by ring
    rw [e2] at this; linarith [Real.pi_gt_three]
  have : latticeReduce P.baseModulus y = y := by
    conv_rhs => rw [e]
    rw [hj, hk]; simp [rectangularLatticePoint]
  exact ⟨this, by rw [← this]; exact hr⟩

lemma logNorm_deriv_div_le_harmonicPartBound (h : EndRegionHypotheses P) {y : ℂ} (hy : y ∈ terminalDepthLevelSet P.constants P.baseModulus) : logNorm (deriv (twistCoordOfLog P.baseModulus) y / twistCoordOfLog P.baseModulus y) ≤ harmonicPartBound P.constants P.baseModulus := by
  have hc : ContinuousOn (fun x => logNorm (deriv (twistCoordOfLog P.baseModulus) x / twistCoordOfLog P.baseModulus x)) (terminalDepthLevelSet P.constants P.baseModulus) := by
    intro x hx
    obtain ⟨hr, hn⟩ := latticeReduce_eq_self_and_norm_le_of_mem h hx
    have hS := hx.1
    simp only [offPunctures, mem_ofPred_eq] at hS
    rw [hr] at hS
    obtain ⟨ha, hd, -, hz, -⟩ := (h.punctureEstimatesHold P.baseModulus (by linarith [baseModulus_ge h])).analyticAt_twistCoordOfLog x (by linarith) hS.2
    have hv : twistCoordOfLog P.baseModulus x ≠ 0 := fun e => hS.1 (hz.1 e)
    have hk := (h.traceSecondDerivRules.traceSecondDeriv_log_norm (ha.deriv.div ha hv) (div_ne_zero hd hv)).1
    exact (SmoothAt.continuousAt hk).continuousWithinAt
  exact le_csSup ((isCompact_terminalDepthLevelSet h).bddAbove_image hc) (mem_image_of_mem _ hy)

end MonopoleEquations.CuspDensityMaxSubsolution
