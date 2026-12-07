import MonopoleEquations.CuspNeckDensities.CuspEstimates
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.DensityPositivity
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

theorem PositivityHypotheses.initialDepth_add_twelve_le_cuspDepthThreshold (H : PositivityHypotheses P) : P.constants.initialDepth + 12 ≤ P.cuspDepthThreshold := by unfold LengthIndependentData.cuspDepthThreshold; linarith [H.isAdmissible.initialDepth_add_two_le_terminalDepth]

theorem PositivityHypotheses.cuspDensity_smooth_and_traceSecondDeriv_pos (H : PositivityHypotheses P) {t τ : ℝ} (ht : P.InScaleRange t) {x : ℂ} (hx : x ∈ P.densityDomain t) (hbe : P.cuspDepthThreshold ≤ P.cuspDepthOfData x) :
    IsSmoothNear (cuspDensity P.constants P.baseModulus t) (latticeReduce P.baseModulus (P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) x)) ∧
      0 < traceSecondDeriv (cuspDensity P.constants P.baseModulus t) (latticeReduce P.baseModulus (P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) x)) := by
  have hl : (10 : ℝ) < P.baseModulus := by linarith [H.le_baseModulus]
  have htw := (H.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) hl x).2.2
  have hSW := ((H.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint P.baseModulus (1 - smoothStep (τ - 2)) hl x 0 0).2.2.2.2.2.1).2 hx.1
  have hbs := H.initialDepth_add_twelve_le_cuspDepthThreshold
  have hs1 := H.isAdmissible.twenty_le_initialDepth
  unfold cuspDepth at htw
  split_ifs at htw with hw
  · have hle := triangularEndDepthSum_horizontalNeg_conj_le P.constants (by linarith) (twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus (P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) x)))
    have hdeep : P.constants.initialDepth + 1 < |2 * logNorm (twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus (P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) x)))| := by linarith
    have heq := triangularEndDepthSum_horizontalNeg_conj_eq_abs P.constants (by linarith) _ hdeep.le
    rw [heq] at htw
    obtain ⟨ha, hd, -, hz, -⟩ := H.punctureCoordSpec.analyticAt_twistCoordOfLog _ (by linarith) hSW.2
    have hv : twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus (P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) x)) ≠ 0 := fun h => hSW.1 (hz.1 h)
    have ht1 : t * (P.constants.lengthOffset + |2 * logNorm (twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus (P.twistedCoordinate P.baseModulus (1 - smoothStep (τ - 2)) x)))|) < 1 := by
      rw [htw]; have := hx.2; rwa [abs_of_nonneg ht.1] at this
    exact isSmoothNear_and_traceSecondDeriv_cuspDensity_pos_of_abs H.sumSecondDerivProperties H.profileFunctionProperties (by linarith [H.isAdmissible.one_le_lengthOffset]) (by linarith) ha hv hd hdeep ht.1 ht1
  · linarith

theorem PositivityHypotheses.not_eventually_cuspDepth_eq_threshold (H : PositivityHypotheses P) {x : ℂ} (hx : x ∈ offPunctures P.baseModulus) (hbe : P.cuspDepthThreshold ≤ P.cuspDepthOfData x) :
    ¬ ∀ᶠ y in 𝓝 x, P.cuspDepthOfData y = P.cuspDepthThreshold := by
  intro hall
  have hbs := H.initialDepth_add_twelve_le_cuspDepthThreshold
  have hs1 := H.isAdmissible.twenty_le_initialDepth
  have hbpos : 0 < P.cuspDepthOfData x := by linarith
  obtain ⟨hn, -, -⟩ := H.cusp_estimates_of_cuspDepth_ne_zero hx hbpos.ne'
  have hr : latticeReduce P.baseModulus x = x - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x) := rfl
  obtain ⟨ha, hd, -, hz, -⟩ := H.punctureCoordSpec.analyticAt_twistCoordOfLog (latticeReduce P.baseModulus x) (by linarith) hx.2
  have hv : twistCoordOfLog P.baseModulus (latticeReduce P.baseModulus x) ≠ 0 := fun h => hx.1 (hz.1 h)
  rw [hr] at ha hd hv
  have hA : AnalyticAt ℂ (fun y => twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x))) x :=
    ha.comp (f := fun y => y - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x)) (by fun_prop)
  have hD' : deriv (fun y => twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x))) x ≠ 0 := by
    rw [deriv_comp_sub_const]; exact hd
  have hlog := H.sumSecondDerivProperties.traceSecondDeriv_log_norm hA hv
  have hev : ∀ᶠ y in 𝓝 x, P.cuspDepthOfData y = 2 * |Real.log ‖twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x))‖| := by
    filter_upwards [ball_mem_nhds x (show (0 : ℝ) < 1 / 10 by norm_num),
      (H.continuousAt_cuspDepth hx).eventually (lt_mem_nhds (show P.constants.initialDepth + 1 < P.cuspDepthOfData x by linarith))] with y hy hby
    rw [mem_ball, dist_eq_norm] at hy
    obtain ⟨hj, hk⟩ := H.latticeIndex_eq_of_near_reduced (by linarith) hy
    have hry : latticeReduce P.baseModulus y = y - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x) := by rw [latticeReduce_eq_sub_latticePoint, hj, hk]
    have hnr : ‖latticeReduce P.baseModulus y‖ < 1 := by
      rw [hry]
      have := norm_sub_le_norm_sub_add_norm_sub y x (rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x))
      rw [← hr] at this; linarith
    have := (H.depthProperties.cuspDepth_le_two_mul_abs_logNorm y hnr).2 (Or.inr hby.le)
    rw [this, hry]; rfl
  have hL0 : 2 * |Real.log ‖twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x))‖| = P.cuspDepthThreshold := by
    rw [← hev.self_of_nhds, hall.self_of_nhds]
  have hLc : ContinuousAt (fun y => Real.log ‖twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x))‖) x :=
    SmoothAt.continuousAt hlog.1
  have hLx : Real.log ‖twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x))‖ ≠ 0 := by
    intro h; rw [h] at hL0; simp at hL0; linarith
  have hconst : (fun y => Real.log ‖twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x))‖) =ᶠ[𝓝 x]
      fun _ => Real.log ‖twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x))‖ := by
    rcases lt_or_gt_of_ne hLx with hneg | hpos
    · filter_upwards [hev, hall, hLc.eventually (gt_mem_nhds hneg)] with y h1 h2 h3
      rw [h2] at h1
      rw [abs_of_neg hneg] at hL0; rw [abs_of_neg h3] at h1; linarith
    · filter_upwards [hev, hall, hLc.eventually (lt_mem_nhds hpos)] with y h1 h2 h3
      rw [h2] at h1
      rw [abs_of_pos hpos] at hL0; rw [abs_of_pos h3] at h1; linarith
  have := (H.sumSecondDerivProperties.traceSecondDeriv_congr_of_eventuallyEq hconst).2
  rw [gradNormSq_const, hlog.2.2] at this
  have hp : 0 < ‖deriv (fun y => twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x))) x /
      twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x))‖ ^ 2 := by
    have := div_ne_zero hD' hv
    positivity
  linarith

end MonopoleEquations.DensityPositivity
