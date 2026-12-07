import MonopoleEquations.CuspNeckDensities.ThickRescaledChartHolomorphy
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.ThickPuncturedDiscCharts

theorem exists_hasUniformChart_fibreDataOfScale (P : LengthIndependentData) (hs : P.StandardHypotheses) (hbp : BasePotentialStrictlySubharmonic P.constants) (hflat : UniformRescaledDiscBounds) (hca : MonopoleEquations.SurfaceDegenerationHypotheses.CarriesHolomorphicallySpec) (hlap : TraceSecondDerivRules)
    (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) (hprof : ProfileFunctionProperties) (hA : UniformDerivBoundsClosedUnderAlgebra) (hC : UniformDerivBoundsClosedUnderComp) (hF : UniformDerivBoundsSpecialFunctions) (b : ℝ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ t, P.InScaleRange t → t * (P.constants.lengthOffset + b + 1) ≤ 1 / 2 → ∀ x₀ ∈ offPunctures P.baseModulus, ‖x₀‖ < 1 →
      ‖localCoordAtOne (exp x₀)‖ ≤ Real.exp (-(2 * P.baseModulus) + P.thickRadius) → P.cuspDepthOfData x₀ ≤ b → ∀ s₀,
      HasUniformChart P.constants.lengthOffset (offPunctures P.baseModulus) (rectangularLatticePoint P.baseModulus) P.cuspDepthOfData (fibreDataOfScale P t) C₂ s₀ (Ioc 0 (scaleOfModulus P.constants P.baseModulus)) x₀ 1 := by
  have hok := hs.isAdmissible
  have hA1 := hok.one_le_lengthOffset
  have hl0 : 0 < P.baseModulus := by have := hok.hundred_mul_terminalDepth_add_lengthOffset_le; have := hok.initialDepth_add_two_le_terminalDepth; have := hok.twenty_le_initialDepth; nlinarith
  have htl : 0 < scaleOfModulus P.constants P.baseModulus := by unfold scaleOfModulus; apply inv_pos.2; linarith
  obtain ⟨hK, hO, hKO, hKyo⟩ := isCompact_compactDomain_and_isOpen_openDomain P b hok
  obtain ⟨hu, hf, hbq⟩ := contDiffOn_openDomain P b hs hpun hath hprof
  have hpos := traceSecondDeriv_basePotentialConj_pos P b hs hbp hpun hath hprof hca hlap
  obtain ⟨r₀, hr₀, hsl⟩ := exists_radius_norm_fibreFactorOfCentre_div_sub_one_lt P b hs hpun hath hprof
  obtain ⟨r, C₁, hr, hrr, hC₁, hq⟩ := hflat (openDomain P b) (compactDomain P b) (chartParameters P) (basePotentialConj P.constants) (logShiftedDepthSum P) r₀ (1 / 100) hO hK hKO
    hf hu hbq hpos hr₀ (by norm_num)
  obtain ⟨CJ, hCJ0, hJ⟩ := exists_uniform_jetBoundedOn_rescaled_chart_functions P b hA hC r C₁ hr htl.le (fun q hq' => (hq q hq').2)
  refine ⟨max CJ C₁ + 1, by positivity, ?_⟩
  intro t ht htb x₀ hx₀ hx1 hxx hbe s₀
  obtain ⟨hy0K, hpsi0⟩ := radialTwistMap_mem_compactCentreSet_and_untwistedLogCoord_eq P b hs hpun hath x₀ hx₀ hx1 hxx hbe
  set y₀ := P.radialTwistMap 1 (twistCoordOfLog P.baseModulus x₀) with hy₀
  have hq0 : ((t, (0 : ℝ)), y₀) ∈ compactDomain P b := ⟨⟨ht.1, ht.2, htb, le_rfl, htl.le⟩, hy0K⟩
  obtain ⟨hqO, hJq⟩ := hq _ hq0
  have hyK : ∀ ξ ∈ closedBall (0 : ℂ) 1, y₀ + r * ξ ∈ openCentreNhd P b := fun ξ hξ => (hqO ξ hξ).1.2
  have hyK' : ∀ ξ ∈ ball (0 : ℂ) 1, y₀ + r * ξ ∈ openCentreNhd P b := fun ξ hξ => hyK ξ (ball_subset_closedBall hξ)
  have hPs := untwistedLogCoord_spec P b hs hpun hath
  have hee0 : fibreFactorOfCentre P y₀ ≠ 0 := (MonopoleEquations.ConjugateBasePotentialPositivity.latticePhaseForm_eq_logDerivative P b hs hpun hath P.baseModulus le_rfl y₀ (hKyo hy0K)).2.1
  have hsl2 : ∀ ξ ∈ ball (0 : ℂ) 1, (fibreFactorOfCentre P y₀)⁻¹ * fibreFactorOfCentre P (y₀ + r * ξ) ∈ slitPlane := by
    intro ξ hξ
    have hd : ‖y₀ + r * ξ - y₀‖ < r₀ := by
      simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
      have : ‖ξ‖ < 1 := by simpa using hξ
      nlinarith [norm_nonneg ξ]
    have h1 := hsl y₀ hy0K (y₀ + r * ξ) hd
    rw [div_eq_inv_mul] at h1
    rw [mem_slitPlane_iff]; left
    have h2 := Complex.abs_re_le_norm ((fibreFactorOfCentre P y₀)⁻¹ * fibreFactorOfCentre P (y₀ + r * ξ) - 1)
    rw [sub_re, one_re] at h2
    linarith [(abs_lt.1 (lt_of_le_of_lt h2 h1)).1]
  obtain ⟨jU, jph, jbh, jZ, jlbe⟩ := hJ t y₀ ⟨ht.1, ht.2, htb⟩ hy0K
  have hWsub : Ioc 0 (scaleOfModulus P.constants P.baseModulus) ×ˢ ball (0 : ℂ) 1 ⊆ Icc 0 (scaleOfModulus P.constants P.baseModulus) ×ˢ ball 0 1 :=
    prod_mono Ioc_subset_Icc_self subset_rfl
  have hCJ : CJ ≤ max CJ C₁ + 1 := by linarith [le_max_left CJ C₁]
  have hC1 : C₁ ≤ max CJ C₁ + 1 := by linarith [le_max_right CJ C₁]
  refine ⟨fun ξ => untwistedLogCoord P (y₀ + r * ξ), fun p => p.2,
    fun p => ((Real.log ‖fibreFactorOfCentre P (y₀ + r * p.2)‖ - Real.log ‖fibreFactorOfCentre P y₀‖ : ℝ) : ℂ),
    fun p => basePotentialConj P.constants ((t, p.1), y₀ + r * p.2) + 2 * Real.log r, fun p => endDepthSumConj P.constants (y₀ + r * p.2),
    fun ξ => (Complex.log (fibreFactorOfCentre P (y₀ + r * ξ) / fibreFactorOfCentre P y₀)).im, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [mul_zero, add_zero]; exact hpsi0
  · exact fun ξ hξ => (hPs _ (hyK' ξ hξ)).2.1
  · intro ξ hξ
    have hE := (MonopoleEquations.ConjugateBasePotentialPositivity.latticePhaseForm_eq_logDerivative P b hs hpun hath P.baseModulus le_rfl _ (hyK' ξ hξ)).1.self_of_nhds
    have hp := (hPs _ (hyK' ξ hξ)).2.2.2.1.self_of_nhds
    have ha : ContDiffAt ℝ ∞ (fun ξ : ℂ => y₀ + r * ξ) ξ := by fun_prop
    have h1 : ContDiffAt ℝ ∞ (fun ξ => fibreFactorOfCentre P (y₀ + r * ξ)) ξ :=
      (ContDiffAt.comp (g := P.fibreFactorHorizontalNeg 0 0) ξ hE (ContDiffAt.comp (g := untwistedLogCoord P) ξ hp ha) :
        ContDiffAt ℝ ∞ (P.fibreFactorHorizontalNeg 0 0 ∘ untwistedLogCoord P ∘ fun ξ : ℂ => y₀ + r * ξ) ξ)
    have h2 : ContDiffAt ℝ ∞ (fun ξ => fibreFactorOfCentre P (y₀ + r * ξ) / fibreFactorOfCentre P y₀) ξ := h1.div_const _
    have hsl3 : fibreFactorOfCentre P (y₀ + r * ξ) / fibreFactorOfCentre P y₀ ∈ slitPlane := by rw [div_eq_inv_mul]; exact hsl2 ξ hξ
    have h3 : ContDiffAt ℝ ∞ Complex.log (fibreFactorOfCentre P (y₀ + r * ξ) / fibreFactorOfCentre P y₀) :=
      (contDiffAt_log hsl3).restrict_scalars ℝ
    exact ((Complex.imCLM.contDiff.contDiffAt.comp _ (h3.comp ξ h2)) :
      ContDiffAt ℝ ∞ (Complex.imCLM ∘ Complex.log ∘ fun ξ => fibreFactorOfCentre P (y₀ + r * ξ) / fibreFactorOfCentre P y₀) ξ).contDiffWithinAt
  · exact fun ξ _ => rfl
  · exact ⟨jetBoundedOn_mono jZ hCJ hWsub, jetBoundedOn_mono jph hCJ hWsub, jetBoundedOn_mono jU hCJ hWsub, jetBoundedOn_mono jbh hCJ hWsub⟩
  · intro σ _ ξ _ v
    have : fderiv ℝ (fun y : ℂ => ((σ, y) : ℝ × ℂ).2) ξ = ContinuousLinearMap.id ℝ ℂ := fderiv_id'
    rw [this, ContinuousLinearMap.id_apply]
    have : (1 : ℝ) ≤ max CJ C₁ + 1 := by linarith [le_max_right CJ C₁]
    nlinarith [norm_nonneg v]
  · exact fun σ hσ ξ hξ => carriesHolomorphicallyAt_untwistedLogCoord_rescaled P b hs hpun hath t σ r y₀ hr hσ.1 hσ.2 hyK' hsl2 hee0 ξ hξ
  · intro σ hσ ξ hξ
    have hqσ : ((t, σ), y₀) ∈ compactDomain P b := ⟨⟨ht.1, ht.2, htb, hσ.1.le, hσ.2⟩, hy0K⟩
    obtain ⟨hqO', _⟩ := hq _ hqσ
    obtain ⟨hmO, hlapb, _⟩ := hqO' ξ (ball_subset_closedBall hξ)
    have hsm : IsSmoothNear (fun y : ℂ => basePotentialConj P.constants ((t, σ), y₀ + r * y)) ξ := by
      have hcont : Continuous (fun y : ℂ => (((t, σ), y₀ + r * y) : (ℝ × ℝ) × ℂ)) := by fun_prop
      have hpre : ∀ᶠ y in 𝓝 ξ, ((t, σ), y₀ + r * y) ∈ openDomain P b :=
        hcont.continuousAt.preimage_mem_nhds (hO.mem_nhds hmO)
      filter_upwards [hpre] with y hy
      have hca' : ContDiffAt ℝ ∞ (fun y : ℂ => (((t, σ), y₀ + r * y) : (ℝ × ℝ) × ℂ)) y := by fun_prop
      exact (ContDiffAt.comp (g := basePotentialConj P.constants) y (hu.contDiffAt (hO.mem_nhds hy)) hca' :
        ContDiffAt ℝ ∞ (basePotentialConj P.constants ∘ fun y : ℂ => (((t, σ), y₀ + r * y) : (ℝ × ℝ) × ℂ)) y)
    have hsc : IsSmoothNear (fun _ : ℂ => 2 * Real.log r) ξ := Eventually.of_forall fun _ => contDiffAt_const
    refine ⟨fun y => basePotentialConj P.constants ((t, σ), y₀ + r * y) + 2 * Real.log r, ?_, Eventually.of_forall fun y => rfl, ?_⟩
    · filter_upwards [hsm] with y hy using hy.add contDiffAt_const
    · show (max CJ C₁ + 1)⁻¹ ≤ Laplacian.laplacian (fun y => basePotentialConj P.constants ((t, σ), y₀ + r * y) + 2 * Real.log r) ξ
      rw [hca.traceIteratedFDeriv_eq_traceSecondDeriv, (hlap.traceSecondDeriv_add_sub hsm hsc).1, hlap.traceSecondDeriv_const, add_zero]
      exact le_trans (inv_anti₀ (by linarith) hC1) hlapb
  · intro σ _ ξ hξ
    refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hξ] with y hy
    show P.cuspDepthOfData (untwistedLogCoord P (y₀ + r * y)) = (0 : ℂ).re + endDepthSumConj P.constants (y₀ + r * y)
    rw [(hPs _ (hyK' y hy)).2.2.2.2.1]; simp
  · have hbe0 : P.cuspDepthOfData x₀ = endDepthSumConj P.constants y₀ := by
      have := (hPs _ (hKyo hy0K)).2.2.2.2.1; rwa [hpsi0] at this
    refine ⟨?_, ?_⟩
    · refine jetBoundedOn_congr isOpen_ball ?_ (jetBoundedOn_mono jlbe hCJ subset_rfl)
      intro ξ hξ
      simp only [(hPs _ (hyK' ξ hξ)).2.2.2.2.1, hbe0]
    · intro ξ hξ
      have he : (fun ξ => Real.log (P.constants.lengthOffset + P.cuspDepthOfData (untwistedLogCoord P (y₀ + r * ξ)))) =ᶠ[𝓝 ξ]
          fun ξ => logShiftedDepthSum P ((t, 0), y₀ + r * ξ) := by
        filter_upwards [isOpen_ball.mem_nhds hξ] with y hy
        simp only [logShiftedDepthSum, (hPs _ (hyK' y hy)).2.2.2.2.1]
      rw [he.fderiv_eq]
      exact (hqO ξ (ball_subset_closedBall hξ)).2.2
  · intro ξ
    by_cases h : ∃ ξ' ∈ ball (0 : ℂ) 1, ∃ j k, untwistedLogCoord P (y₀ + r * ξ') = ξ + rectangularLatticePoint P.baseModulus j k
    · obtain ⟨ξ', hξ', j, k, hjk⟩ := h
      refine ⟨{ξ'}, by simp, ?_⟩
      rintro ξ'' hξ'' ⟨j', k', h'⟩
      have h' : untwistedLogCoord P (y₀ + r * ξ'') = ξ + rectangularLatticePoint P.baseModulus j' k' := h'
      have hn1 := (hPs _ (hyK' ξ' hξ')).1
      have hn2 := (hPs _ (hyK' ξ'' hξ'')).1
      have hdiff : rectangularLatticePoint P.baseModulus (j' - j) (k' - k) = untwistedLogCoord P (y₀ + r * ξ'') - untwistedLogCoord P (y₀ + r * ξ') := by
        rw [h', hjk]; unfold rectangularLatticePoint; push_cast; ring
      have hsmall : ‖rectangularLatticePoint P.baseModulus (j' - j) (k' - k)‖ < 2 := by
        rw [hdiff]
        calc _ ≤ ‖untwistedLogCoord P (y₀ + r * ξ'')‖ + ‖untwistedLogCoord P (y₀ + r * ξ')‖ := norm_sub_le _ _
          _ < 2 := by linarith
      have hl4 : 4 < P.baseModulus := by have := hok.hundred_mul_terminalDepth_add_lengthOffset_le; have := hok.initialDepth_add_two_le_terminalDepth; have := hok.twenty_le_initialDepth; linarith
      obtain ⟨hj, hk⟩ := eq_zero_of_norm_latticePoint_lt_two P.baseModulus hl4 _ _ hsmall
      have he : untwistedLogCoord P (y₀ + r * ξ'') = untwistedLogCoord P (y₀ + r * ξ') := by
        rw [h', hjk, sub_eq_zero.1 hj, sub_eq_zero.1 hk]
      have he2 := injOn_untwistedLogCoord P b hs hpun hath (hyK' ξ'' hξ'') (hyK' ξ' hξ') he
      have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      simp only [Finset.mem_singleton]
      exact mul_left_cancel₀ hr0 (add_left_cancel he2)
    · exact ⟨∅, by simp, fun ξ' hξ' hex => absurd ⟨ξ', hξ', hex⟩ h⟩

end MonopoleEquations.ThickPuncturedDiscCharts
