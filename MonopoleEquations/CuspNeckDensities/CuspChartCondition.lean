import MonopoleEquations.CuspNeckDensities.CuspChartDensity
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact ProfileFunctionProperties] [Fact TraceSecondDerivRules] [Fact CarriesHolomorphicallySpec]

theorem hasCuspCharts (P : LengthIndependentData) (hP : P.StandardHypotheses) : P.HasCuspCharts := by
  obtain ⟨b2, hb2, hU⟩ := hP.densityProperties.exists_density_eq_cuspDensity_of_deep
  have hs1 := hP.isAdmissible.twenty_le_initialDepth; have hs3 := hP.isAdmissible.initialDepth_add_two_le_terminalDepth
  set K := b2 + P.constants.initialDepth + 10 with hK
  obtain ⟨CU, hCU0, hCU⟩ := exists_iteratedFDeriv_normalizedLogDensity_le P.constants.lengthOffset
  obtain ⟨CL, hCL0, hCL⟩ := exists_iteratedFDeriv_log_one_sub_re_le
  obtain ⟨CZ, hCZ0, hCZ⟩ := exists_iteratedFDeriv_snd_le
  set C := max (max CU CL) (max CZ 50000) with hC
  have hC1 : 1 ≤ C := le_trans (by norm_num) (le_trans (le_max_right CZ 50000) (le_max_right _ _))
  have hCU' : CU ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCL' : CL ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCZ' : CZ ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC5 : (50000 : ℝ) ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨4 * (K + P.constants.lengthOffset) + 4, C, hC1, fun t ht x₀ hx₀ hn hb hts p σ₀ Wd hDom => ?_⟩
  have h : CentreHypotheses P K x₀ := ⟨hP, hx₀, hn, hb, by linarith⟩
  have hbK : b2 ≤ 2 * K := by linarith
  refine ⟨cuspChart P x₀, fun q => q.2, fun _ => 0, chartDensity P x₀ t, fun _ => 0, angleShear P x₀, ?_⟩
  have hSq : Wd ×ˢ ball (0 : ℂ) 1 ⊆ realProdUnitBall := prod_mono (subset_univ _) subset_rfl
  have jU := isSmoothNear_and_iteratedFDeriv_le_of_eqOn isOpen_realProdUnitBall (hCU (h.normalFormParams ht hts)) (fun q hq => h.chartDensity_eq_normalizedLogDensity ht hts hq)
  refine
    { map_zero_eq_center := h.cuspChart_zero
      mapsTo_ball := fun ξ hξ => h.cuspChart_mem_offPunctures hξ
      contDiffOn_phaseCorrection := ?_
      coord_eq_self_at_base := fun _ _ => rfl
      jetBoundedOn := ⟨fun q hq => ⟨(hCZ q (hSq hq)).1, fun j hj => ((hCZ q (hSq hq)).2 j hj).trans hCZ'⟩,
        jetBoundedOn_zero C (by linarith) _,
        fun q hq => ⟨(jU q (hSq hq)).1, fun j hj => ((jU q (hSq hq)).2 j hj).trans hCU'⟩,
        jetBoundedOn_zero C (by linarith) _⟩
      norm_le_mul_norm_fderiv_coord := ?_
      carriesHolomorphicallyAt := ?_
      exists_smooth_potential_pos := ?_
      exists_analyticAt_harmonic := ?_
      jetBoundedOn_log_cuspDepth := ?_
      exists_finset_card_le_multiplicity := ?_ }
  · exact (contDiff_const.mul (imCLM.contDiff)).contDiffOn
  · intro σ _ ξ _ v
    rw [show (fun y : ℂ => (fun q : ℝ × ℂ => q.2) (σ, y)) = id from rfl, fderiv_id]
    simp only [ContinuousLinearMap.coe_id', id_eq]
    nlinarith [norm_nonneg v]
  · intro σ _ ξ hξ
    have hD := hDom σ
    refine ⟨cuspComplexCoordinate P x₀ (p σ).1 (p σ).2, fun z => holomorphicAlphaCoeff P x₀ (p σ).1 * z, h.analyticAt_cuspComplexCoordinate hξ _ _, h.deriv_cuspComplexCoordinate_ne_zero hξ _ _,
      analyticAt_const.mul analyticAt_id, h.isSmoothNear_cuspChart hξ, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hξ] with y hy
    exact ⟨h.complexCoordinate_cuspChart hy hD, h.density_cuspChart_add_logNorm_deriv_eq hU hbK ht hts hD hy, h.phaseForm_comp_fderiv_cuspChart _ hy⟩
  · intro σ _ ξ hξ
    have hs : IsSmoothNear (chartDensity P x₀ t) (0, ξ) := (jU (0, ξ) ⟨trivial, hξ⟩).1
    refine ⟨fun y => chartDensity P x₀ t (0, y), ?_, Filter.Eventually.of_forall fun y => rfl, ?_⟩
    · have hc : Continuous fun y : ℂ => ((0 : ℝ), y) := continuous_const.prodMk continuous_id
      have := hc.continuousAt.eventually hs
      filter_upwards [this] with y hy
      exact hy.comp y (contDiffAt_const.prodMk contDiffAt_id)
    · refine le_trans ?_ (h.le_traceSecondDeriv_chartDensity ht hts hξ)
      rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hC5
  · intro σ _ ξ hξ
    refine ⟨fun z => (P.cuspDepthOfData x₀ : ℂ) - ((2 * logNormSign P x₀ * cuspScale P x₀ : ℝ) : ℂ) * z, by fun_prop, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hξ] with y hy
    rw [h.cuspDepth_cuspChart hy]; simp
  · refine ⟨fun ξ hξ => ?_, fun ξ hξ => h.norm_fderiv_log_cuspDepth_cuspChart_le hξ⟩
    have := isSmoothNear_and_iteratedFDeriv_le_of_eqOn isOpen_ball (hCL (h.normalFormParams ht hts)) (fun ξ hξ => h.log_cuspDepth_cuspChart_sub_log_eq hξ) ξ hξ
    exact ⟨this.1, fun j hj => (this.2 j hj).trans hCL'⟩
  · intro ξ
    obtain ⟨T, hT, hT'⟩ := h.exists_finset_card_le_of_cuspChart_eq_add ξ
    refine ⟨T, hT.trans ?_, hT'⟩
    have := h.lengthOffset_add_cuspDepth_pos
    nlinarith

end MonopoleEquations.CuspCharts

namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.CuspCharts
theorem cuspConditionHolds [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact MonopoleEquations.BubbleGluing.ProfileFunctionProperties] [Fact TraceSecondDerivRules] [Fact CarriesHolomorphicallySpec] : CuspConditionHolds :=
  fun P hP => hasCuspCharts P hP
instance instFactCuspChartEstimates [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold] [Fact MonopoleEquations.BubbleGluing.ProfileFunctionProperties] [Fact TraceSecondDerivRules] [Fact CarriesHolomorphicallySpec] : Fact CuspConditionHolds :=
  ⟨cuspConditionHolds⟩
end MonopoleEquations.SurfaceDegenerationHypotheses
