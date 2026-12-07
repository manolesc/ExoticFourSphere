import MonopoleEquations.AreaEstimates.FibreFactorSmoothness
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
noncomputable section

namespace MonopoleEquations.BasePotentialConjSmoothness

lemma isCompact_compactCentreSet_and_subset (P : LengthIndependentData) (b : ℝ) : IsCompact (MonopoleEquations.ThickPuncturedDiscCharts.compactCentreSet P b) ∧
    MonopoleEquations.ThickPuncturedDiscCharts.compactCentreSet P b ⊆ MonopoleEquations.ThickPuncturedDiscCharts.openCentreNhd P b := by
  constructor
  · apply Metric.isCompact_of_isClosed_isBounded
    · exact (isClosed_le continuous_const continuous_norm).inter ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le (continuous_const.mul (continuous_norm.comp (continuous_id.add continuous_const)))
          (continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const)))))
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := Real.exp (MonopoleEquations.ThickPuncturedDiscCharts.logRadiusBound P b))).subset ?_
      intro y hy
      rw [mem_closedBall, dist_zero_right]; exact hy.2.1
  · intro y ⟨h1, h2, h3⟩
    refine ⟨lt_of_lt_of_le (Real.exp_lt_exp.2 (by linarith)) h1,
      lt_of_le_of_lt h2 (Real.exp_lt_exp.2 (by linarith)), ?_⟩
    by_cases hy : y + 1 = 0
    · have e1 : y + 1 = 0 := hy
      have : y - 1 = -2 := by linear_combination e1
      rw [hy, this]; norm_num
    · have hp : 0 < ‖y + 1‖ := norm_pos_iff.2 hy
      have : Real.exp (-(P.thickRadius + 1)) < Real.exp (-P.thickRadius) := Real.exp_lt_exp.2 (by linarith)
      nlinarith

end MonopoleEquations.BasePotentialConjSmoothness

namespace MonopoleEquations.ConjugateBasePotentialPositivity
open MonopoleEquations.BasePotentialConjSmoothness

theorem contDiffOn_openDomain (P : LengthIndependentData) (b : ℝ) (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) (hprof : ProfileFunctionProperties) :
    ContDiffOn ℝ ∞ (MonopoleEquations.ThickPuncturedDiscCharts.basePotentialConj P.constants) (MonopoleEquations.ThickPuncturedDiscCharts.openDomain P b) ∧
    ContDiffOn ℝ ∞ (MonopoleEquations.ThickPuncturedDiscCharts.chartParameters P) (MonopoleEquations.ThickPuncturedDiscCharts.openDomain P b) ∧
    ContDiffOn ℝ ∞ (MonopoleEquations.ThickPuncturedDiscCharts.logShiftedDepthSum P) (MonopoleEquations.ThickPuncturedDiscCharts.openDomain P b) := by
  have hbq : ∀ q ∈ MonopoleEquations.ThickPuncturedDiscCharts.openDomain P b, ContDiffAt ℝ ∞ (MonopoleEquations.ThickPuncturedDiscCharts.logShiftedDepthSum P) q :=
    fun q hq => contDiffAt_logShiftedDepthSum hs hq.2
  refine ⟨fun q hq => (contDiffAt_basePotentialConj hs hprof hq).contDiffWithinAt, fun q hq => ?_,
    fun q hq => (hbq q hq).contDiffWithinAt⟩
  apply ContDiffAt.contDiffWithinAt
  have h2 := (contDiffAt_log_norm_fibreFactorOfCentre hs hpun hq.2).comp q contDiffAt_snd
  have h3 := (contDiffAt_endDepthSumConj hs hq.2).comp q contDiffAt_snd
  exact (contDiffAt_basePotentialConj hs hprof hq).prodMk (h2.prodMk (h3.prodMk (hbq q hq)))

theorem exists_pos_norm_fibreFactorOfCentre_div_sub_one_lt (P : LengthIndependentData) (b : ℝ) (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) (hprof : ProfileFunctionProperties) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ y₀ ∈ MonopoleEquations.ThickPuncturedDiscCharts.compactCentreSet P b, ∀ y, ‖y - y₀‖ < r₀ →
      ‖MonopoleEquations.ThickPuncturedDiscCharts.fibreFactorOfCentre P y / MonopoleEquations.ThickPuncturedDiscCharts.fibreFactorOfCentre P y₀ - 1‖ < 1 := by
  obtain ⟨hK, hKo⟩ := isCompact_compactCentreSet_and_subset P b
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open (isOpen_openCentreNhd P b) hKo
  have hK' : IsCompact (cthickening δ (MonopoleEquations.ThickPuncturedDiscCharts.compactCentreSet P b)) := hK.cthickening
  have hcont : ContinuousOn (MonopoleEquations.ThickPuncturedDiscCharts.fibreFactorOfCentre P) (MonopoleEquations.ThickPuncturedDiscCharts.openCentreNhd P b) :=
    fun y hy => (contDiffAt_fibreFactorOfCentre hs hpun hy).1.continuousAt.continuousWithinAt
  have huc := hK'.uniformContinuousOn_of_continuous (hcont.mono hsub)
  have hinv : ContinuousOn (fun y => ‖MonopoleEquations.ThickPuncturedDiscCharts.fibreFactorOfCentre P y‖⁻¹) (MonopoleEquations.ThickPuncturedDiscCharts.compactCentreSet P b) :=
    (hcont.mono hKo).norm.inv₀ (fun y hy => norm_ne_zero_iff.2 (contDiffAt_fibreFactorOfCentre hs hpun (hKo hy)).2)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hinv
  have hC' : 0 < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ', hδ', hu⟩ := huc (1 / max C 1) (by positivity)
  refine ⟨min δ δ', lt_min hδ hδ', fun y₀ hy₀ y hy => ?_⟩
  have hyK : y ∈ cthickening δ (MonopoleEquations.ThickPuncturedDiscCharts.compactCentreSet P b) :=
    mem_cthickening_of_dist_le y y₀ δ _ hy₀ (by rw [dist_eq_norm]; linarith [min_le_left δ δ'])
  have hy₀K : y₀ ∈ cthickening δ (MonopoleEquations.ThickPuncturedDiscCharts.compactCentreSet P b) := self_subset_cthickening _ hy₀
  have hd := hu y hyK y₀ hy₀K (by rw [dist_eq_norm]; linarith [min_le_right δ δ'])
  rw [dist_eq_norm] at hd
  have h0 := (contDiffAt_fibreFactorOfCentre hs hpun (hKo hy₀)).2
  have hn0 : 0 < ‖MonopoleEquations.ThickPuncturedDiscCharts.fibreFactorOfCentre P y₀‖ := norm_pos_iff.2 h0
  have hb := hC y₀ hy₀
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hn0)] at hb
  have hge : 1 / max C 1 ≤ ‖MonopoleEquations.ThickPuncturedDiscCharts.fibreFactorOfCentre P y₀‖ := by
    have e1 : ‖MonopoleEquations.ThickPuncturedDiscCharts.fibreFactorOfCentre P y₀‖ * ‖MonopoleEquations.ThickPuncturedDiscCharts.fibreFactorOfCentre P y₀‖⁻¹ = 1 := mul_inv_cancel₀ hn0.ne'
    have := mul_le_mul_of_nonneg_left (hb.trans (le_max_left C 1)) hn0.le
    rw [div_le_iff₀ hC']; linarith
  rw [show MonopoleEquations.ThickPuncturedDiscCharts.fibreFactorOfCentre P y / MonopoleEquations.ThickPuncturedDiscCharts.fibreFactorOfCentre P y₀ - 1 =
    (MonopoleEquations.ThickPuncturedDiscCharts.fibreFactorOfCentre P y - MonopoleEquations.ThickPuncturedDiscCharts.fibreFactorOfCentre P y₀) / MonopoleEquations.ThickPuncturedDiscCharts.fibreFactorOfCentre P y₀ by field_simp,
    norm_div, div_lt_one hn0]
  linarith

end MonopoleEquations.ConjugateBasePotentialPositivity
