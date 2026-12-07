import MonopoleEquations.CuspNeckDensities.CuspDepthNearPunctures
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDepth
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

variable {P : LengthIndependentData} (hA : TwoArtanhHalfProperties) (hPu : LengthIndependentData.PunctureCoordSpec P.baseModulus) (hl : 30 ≤ P.baseModulus) (hs : 20 ≤ P.constants.initialDepth)
include hA hPu hl hs

theorem contDiffOn_cuspDepth : ContDiffOn ℝ ∞ P.cuspDepthOfData (offPunctures P.baseModulus) := by
  intro x hx
  refine ContDiffAt.contDiffWithinAt ?_
  by_cases hn : ∃ j k : ℤ, ‖x - rectangularLatticePoint P.baseModulus j k‖ < 1 / 5
  · obtain ⟨j, k, hjk⟩ := hn
    set c := rectangularLatticePoint P.baseModulus j k with hc
    have hr : latticeReduce P.baseModulus x = x - c := latticeReduce_eq_sub_of_norm_sub_lt hA (by linarith) (by linarith)
    have hW : x - c ≠ puncturePos P.baseModulus ∧ x - c ≠ -puncturePos P.baseModulus := hr ▸ hx
    have ha := hPu.analyticAt_twistCoordOfLog (x - c) (by linarith) hW.2
    have hv0 : twistCoordOfLog P.baseModulus (x - c) ≠ 0 := fun h => hW.1 (ha.2.2.2.1.1 h)
    have hg : ContDiffAt ℝ ∞ (fun y => twistCoordOfLog P.baseModulus (y - c)) x :=
      ContDiffAt.comp (g := twistCoordOfLog P.baseModulus) (f := fun y : ℂ => y - c) x (ha.1.contDiffAt.restrict_scalars ℝ)
        (contDiffAt_id.sub contDiffAt_const)
    have hlg : ContDiffAt ℝ ∞ (fun y => logNorm (twistCoordOfLog P.baseModulus (y - c))) x :=
      (hg.norm ℝ hv0).log (norm_ne_zero_iff.2 hv0)
    have hG : ContDiffAt ℝ ∞ (fun y => smoothRamp P.constants.initialDepth (-2 * logNorm (twistCoordOfLog P.baseModulus (y - c))) +
        smoothRamp P.constants.initialDepth (2 * logNorm (twistCoordOfLog P.baseModulus (y - c)))) x :=
      ((contDiff_smoothRamp _).contDiffAt.comp x (contDiffAt_const.mul hlg)).add
        ((contDiff_smoothRamp _).contDiffAt.comp x (contDiffAt_const.mul hlg))
    apply hG.congr_of_eventuallyEq
    have hct : ContinuousAt (fun y : ℂ => ‖y - c‖) x := by fun_prop
    have ev : ∀ᶠ y in 𝓝 x, ‖y - c‖ < 1 / 2 := hct.tendsto.eventually_lt_const (by linarith)
    filter_upwards [ev] with y hy
    unfold LengthIndependentData.cuspDepthOfData cuspDepth
    rw [latticeReduce_eq_sub_of_norm_sub_lt hA (by linarith) (show ‖y - c‖ < 2 by linarith), if_pos hy, triangularEndDepthSum_horizontalNeg_eq, logNorm_conj]
  · push Not at hn
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 10)] with y hy
    apply cuspDepth_eq_zero_of_le_norm_latticeReduce hA hPu hl hs
    have h1 := hn (realLatticeIndex P.baseModulus y) (imagLatticeIndex y)
    have h2 : ‖x - y‖ < 1 / 10 := by rw [mem_ball, dist_eq_norm] at hy; rwa [norm_sub_rev]
    have h3 : ‖x - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus y) (imagLatticeIndex y)‖ ≤ ‖y - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus y) (imagLatticeIndex y)‖ + ‖x - y‖ := by
      calc _ = ‖(y - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus y) (imagLatticeIndex y)) + (x - y)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    show 1 / 10 ≤ ‖y - rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus y) (imagLatticeIndex y)‖
    linarith

theorem eventually_lt_cuspDepth_of_not_mem_offPunctures (x : ℂ) (hx : x ∉ offPunctures P.baseModulus) (M : ℝ) : ∀ᶠ y in 𝓝 x, y ∈ offPunctures P.baseModulus → M < P.cuspDepthOfData y := by
  set c := rectangularLatticePoint P.baseModulus (realLatticeIndex P.baseModulus x) (imagLatticeIndex x) with hc
  have hr : latticeReduce P.baseModulus x = x - c := rfl
  have hW0 : x - c = puncturePos P.baseModulus ∨ x - c = -puncturePos P.baseModulus := by
    unfold offPunctures at hx; simp only [mem_setOf_eq, not_and_or, not_not] at hx; rwa [hr] at hx
  obtain ⟨hp0, hp1, hpn⟩ := puncturePos_pos_and_le_and_norm_eq hPu hl
  have hsm : ‖x - c‖ < 1 / 2 := by rcases hW0 with h | h <;> rw [h] <;> simp [abs_of_pos hp0] <;> linarith
  have ht : Tendsto (fun y : ℂ => y - c) (𝓝 x) (𝓝 (x - c)) := (continuous_id.sub continuous_const).tendsto x
  have hct : ContinuousAt (fun y : ℂ => ‖y - c‖) x := by fun_prop
  have ev : ∀ᶠ y in 𝓝 x, ‖y - c‖ < 1 / 2 := hct.tendsto.eventually_lt_const hsm
  filter_upwards [ht.eventually (eventually_lt_abs_logNorm_twistCoordOfLog_near_punctures hPu hl (|M| + P.constants.initialDepth + 1) hW0), ev] with y h1 h2 hy
  have hry : latticeReduce P.baseModulus y = y - c := latticeReduce_eq_sub_of_norm_sub_lt hA (by linarith) (by linarith)
  have hyW : y - c ≠ puncturePos P.baseModulus ∧ y - c ≠ -puncturePos P.baseModulus := hry ▸ hy
  have h3 := h1 hyW.1 hyW.2
  have h4 := abs_nonneg M
  have h5 := abs_nonneg (logNorm (twistCoordOfLog P.baseModulus (y - c)))
  rw [cuspDepth_eq_smoothRamp_of_norm_latticeReduce_lt hA hPu hl hs (by rw [hry]; linarith), hry, smoothRamp_eq_self_of_add_one_le (by linarith)]
  linarith [le_abs_self M]

theorem isCompact_setOf_cuspDepth_le (b : ℝ) : IsCompact {x ∈ offPunctures P.baseModulus | |x.re| ≤ P.baseModulus / 2 ∧ |x.im| ≤ π ∧ P.cuspDepthOfData x ≤ b} := by
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) (P.baseModulus / 2 + π))
  · refine isClosed_iff_frequently.2 fun x hx => ?_
    have hre : |x.re| ≤ P.baseModulus / 2 := (hx.mono fun y hy => hy.2.1).mem_of_closed
      (isClosed_le (continuous_abs.comp continuous_re) continuous_const)
    have him : |x.im| ≤ π := (hx.mono fun y hy => hy.2.2.1).mem_of_closed
      (isClosed_le (continuous_abs.comp continuous_im) continuous_const)
    by_cases hS : x ∈ offPunctures P.baseModulus
    · refine ⟨hS, hre, him, ?_⟩
      by_contra hlt; push Not at hlt
      have hc : ContinuousAt P.cuspDepthOfData x :=
        (contDiffOn_cuspDepth hA hPu hl hs).continuousOn.continuousAt (hPu.isOpen_offPunctures_and_invariant.1.mem_nhds hS)
      obtain ⟨y, hy, hy'⟩ := (hx.and_eventually (hc.eventually (lt_mem_nhds hlt))).exists
      linarith [hy.2.2.2]
    · exfalso
      obtain ⟨y, hy, hy'⟩ := (hx.and_eventually (eventually_lt_cuspDepth_of_not_mem_offPunctures hA hPu hl hs x hS b)).exists
      linarith [hy.2.2.2, hy' hy.1]
  · rintro x ⟨_, h1, h2, _⟩
    rw [mem_closedBall, dist_zero_right]
    calc ‖x‖ ≤ |x.re| + |x.im| := Complex.norm_le_abs_re_add_abs_im x
      _ ≤ _ := by linarith

end MonopoleEquations.CuspDepth
