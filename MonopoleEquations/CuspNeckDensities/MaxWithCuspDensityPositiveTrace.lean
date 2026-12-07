import MonopoleEquations.CuspNeckDensities.ModelPotentialPositiveTrace
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityMaxSubsolution
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.DensityPositivity
open MonopoleEquations.LatticeNeckDensityPositivity

variable {P : LengthIndependentData}

lemma maxWithCuspDensity_eventually_eq (h : EndRegionHypotheses P) {q : (ℝ × ℝ) × ℂ} (hq : q ∈ parameterDomain P) :
    (cuspDepthInCoord P q.2 ≤ P.cuspDepthThreshold → ∀ᶠ q' in 𝓝 q, maxWithCuspDensity P q' = modelPotential P q'.1.1 q'.2) ∧
    (P.cuspDepthThreshold < cuspDepthInCoord P q.2 → ∀ᶠ q' in 𝓝 q, maxWithCuspDensity P q' = regularizedMax P.cutoff (cuspDensityOver P q'.1.2 q'.2) (modelPotential P q'.1.1 q'.2)) := by
  have hbc : ContinuousAt (fun q : (ℝ × ℝ) × ℂ => cuspDepthInCoord P q.2) q :=
    ((contDiffOn_cuspDepthInCoord h).continuousOn.continuousAt ((isOpen_thickOffPunctures h).mem_nhds hq.2.2.1)).comp continuousAt_snd
  have hg := contDiffAt_modelPotential h hq
  have hbs := cuspDepthThreshold_pos h
  refine ⟨fun hle => ?_, fun hgt => ?_⟩
  · rcases lt_or_eq_of_le hle with hlt | heq
    · have hev : ∀ᶠ q' in 𝓝 q, cuspDepthInCoord P q'.2 < P.cuspDepthThreshold := hbc.eventually (gt_mem_nhds hlt)
      filter_upwards [hev] with q' h'
      simp only [maxWithCuspDensity, if_neg (not_lt.2 h'.le)]
    · have hu := contDiffAt_cuspDensityOver h hq (by rw [heq]; exact hbs.ne')
      have hk := cuspDensityOver_add_one_lt_modelPotential h hq heq
      have hc : ContinuousAt (fun q : (ℝ × ℝ) × ℂ => modelPotential P q.1.1 q.2 - cuspDensityOver P q.1.2 q.2) q :=
        hg.continuousAt.sub hu.continuousAt
      have hev : ∀ᶠ q' in 𝓝 q, 1 < modelPotential P q'.1.1 q'.2 - cuspDensityOver P q'.1.2 q'.2 :=
        hc.eventually (lt_mem_nhds (by simp only; linarith))
      filter_upwards [hev] with q' h'
      simp only [maxWithCuspDensity]
      split_ifs
      · exact regularizedMax_eq_right_of_one_le_sub h.standardHypotheses.isAdmissible.isSmoothPositivePart h'.le
      · rfl
  · have hev : ∀ᶠ q' in 𝓝 q, P.cuspDepthThreshold < cuspDepthInCoord P q'.2 := hbc.eventually (lt_mem_nhds hgt)
    filter_upwards [hev] with q' h'
    simp only [maxWithCuspDensity, if_pos h']

lemma traceSecondDeriv_maxWithCuspDensity_pos (h : EndRegionHypotheses P) {τ' t : ℝ} (h0 : 0 ≤ τ') (h1 : τ' ≤ (P.collarLength P.baseBound)⁻¹) (ht : P.InScaleRange t) {Y : ℂ}
    (hY : Y ∈ thickOffPunctures P) (ht1 : t * (P.constants.lengthOffset + cuspDepthInCoord P Y) < 1) :
    ((τ', t), Y) ∈ parameterDomain P ∧ 0 < traceSecondDeriv (fun y => maxWithCuspDensity P ((τ', t), y)) Y := by
  obtain ⟨hss, ha1, ha2, hAB⟩ := smoothing_add_sliceParam_mem_bounds h hY.1
  have hLL : 0 < twoLogCosecantArgBound P := by linarith
  have hABp : 0 < P.collarLength P.baseBound := by linarith
  have htl : 0 < scaleOfModulus P.constants P.baseModulus := by
    unfold scaleOfModulus; have := baseModulus_ge h; have := (constants_bounds h).2.1; apply inv_pos.2; linarith
  have hq : ((τ', t), Y) ∈ parameterDomain P := by
    refine ⟨?_, ?_, hY, ?_⟩
    · simp only; rw [abs_of_nonneg h0]
      have : (P.collarLength P.baseBound)⁻¹ < 2 / P.collarLength P.baseBound := by rw [inv_eq_one_div]; exact div_lt_div_of_pos_right (by norm_num) hABp
      linarith
    · simp only; rw [abs_of_nonneg ht.1]; linarith [ht.2]
    · simp only; rw [abs_of_nonneg ht.1]; exact ht1
  refine ⟨hq, ?_⟩
  have hι : Tendsto (fun y : ℂ => ((τ', t), y)) (𝓝 Y) (𝓝 ((τ', t), Y)) :=
    (continuous_const.prodMk continuous_id).tendsto Y
  obtain ⟨hev1, hev2⟩ := maxWithCuspDensity_eventually_eq h hq
  obtain ⟨hgs, hgp⟩ := isSmoothNear_modelPotential_and_traceSecondDeriv_pos h h0 h1 hY
  rcases le_or_gt (cuspDepthInCoord P Y) P.cuspDepthThreshold with hle | hgt
  · have e : (fun y => maxWithCuspDensity P ((τ', t), y)) =ᶠ[𝓝 Y] modelPotential P τ' := hι.eventually (hev1 hle)
    rw [(h.traceSecondDerivRules.traceSecondDeriv_congr_of_eventuallyEq e).1]; exact hgp
  · have e : (fun y => maxWithCuspDensity P ((τ', t), y)) =ᶠ[𝓝 Y] fun y => regularizedMax P.cutoff (cuspDensityOver P t y) (modelPotential P τ' y) :=
      hι.eventually (hev2 hgt)
    obtain ⟨hus, hup⟩ := isSmoothNear_cuspDensityOver_and_traceSecondDeriv_pos h ht hY hgt ht1
    have hr := (h.regularizedMaxSecondDerivSumGeMin.2 P.cutoff h.standardHypotheses.isAdmissible.isSmoothPositivePart hus hgs).2
    rw [(h.traceSecondDerivRules.traceSecondDeriv_congr_of_eventuallyEq e).1]
    exact lt_of_lt_of_le (lt_min hup hgp) hr

end MonopoleEquations.CuspDensityMaxSubsolution
