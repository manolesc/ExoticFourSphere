import MonopoleEquations.CuspNeckDensities.UntwistedLogCoordinate
import MonopoleEquations.CuspNeckDensities.TraceSecondDerivPositivityNearZero
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.NeckPotentialPositivity
open MonopoleEquations.ThickPuncturedDiscCharts MonopoleEquations.InitialDensityTraceSecondDeriv

lemma smoothRamp_le_max_zero {a x : ℝ} (ha : 0 ≤ a) : smoothRamp a x ≤ max x 0 := by
  by_cases h : x ≤ a
  · rw [smoothRamp_eq_zero_of_le h]; exact le_max_right _ _
  · unfold smoothRamp
    have h1 := Real.smoothTransition.le_one (x - a)
    have h0 := Real.smoothTransition.nonneg (x - a)
    have : x * smoothStep (x - a) ≤ x := by nlinarith
    exact this.trans (le_max_left _ _)

lemma triangularEndDepthSum_conj_le_two_mul_abs_logNorm (c : ConstantChoice) (hs : 0 ≤ c.initialDepth) (w : ℂ) : c.triangularEndDepthSum .horizontalNeg (conj w) ≤ 2 * |logNorm w| := by
  rw [triangularEndDepthSum_horizontalNeg, logNorm_conj]
  have h1 := smoothRamp_le_max_zero (x := -2 * logNorm w) hs
  have h2 := smoothRamp_le_max_zero (x := 2 * logNorm w) hs
  rcases le_total 0 (logNorm w) with h | h
  · rw [abs_of_nonneg h]
    rw [max_eq_right (by linarith)] at h1; rw [max_eq_left (by linarith)] at h2; linarith
  · rw [abs_of_nonpos h]
    rw [max_eq_left (by linarith)] at h1; rw [max_eq_right (by linarith)] at h2; linarith

lemma selfInteractionTerm_apply_zero (A t : ℝ) (hA : A ≠ 0) : selfInteractionTerm A t 0 = 0 := by
  simp [selfInteractionTerm, div_self hA]

lemma one_le_norm_localCoordAtOne_of_far {w : ℂ} (hw : ‖w‖ < 1 / 3 ∨ 3 < ‖w‖) : 1 ≤ ‖localCoordAtOne w‖ := by
  have hsub : ‖w‖ - 1 ≤ ‖w - 1‖ := by
    have := norm_sub_norm_le w 1; simpa using this
  have hsub' : 1 - ‖w‖ ≤ ‖w - 1‖ := by
    have := norm_sub_norm_le 1 w; rw [norm_sub_rev] at this; simpa using this
  have hadd : ‖w + 1‖ ≤ ‖w‖ + 1 := by
    have := norm_add_le w 1; simpa using this
  have hlt : ‖w + 1‖ ≤ 2 * ‖w - 1‖ := by
    rcases hw with h | h <;> linarith
  have hpos : 0 < ‖w + 1‖ := by
    rcases hw with h | h
    · have := norm_sub_norm_le 1 (-w); simp at this
      rw [show (1 : ℂ) + w = w + 1 by ring] at this; linarith
    · linarith [norm_sub_norm_le w (-1), show ‖w - -1‖ = ‖w + 1‖ by rw [sub_neg_eq_add], show ‖(-1 : ℂ)‖ = 1 by simp]
  unfold localCoordAtOne
  rw [norm_div, norm_mul, le_div_iff₀ hpos]
  simp; linarith

section
variable [hP : Fact ProfileFunctionProperties] [hL : Fact TraceSecondDerivRules]

theorem traceSecondDeriv_pos_of_eventuallyEq_basePotentialNeck (P : LengthIndependentData) (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties)
    {l t : ℝ} (hl : P.baseModulus ≤ l) (ht : P.InScaleRange t) {y0 : ℂ} (hy0 : y0 ≠ 0)
    (hX : Real.exp (-l) * ‖y0 + 1‖ < 2 * ‖y0 - 1‖)
    (hb1 : t * (P.constants.lengthOffset + P.constants.triangularEndDepthSum .horizontalNeg (conj y0)) < 1) (hb0 : t * P.constants.lengthOffset < 1)
    {g : ℂ → ℝ} {c0 : ℝ} (hg : g =ᶠ[𝓝 y0] fun y => basePotentialNeck P.constants t (scaleOfModulus P.constants l) (conj y) + c0) :
    0 < traceSecondDeriv g y0 := by
  have hadm := hs.isAdmissible
  have hU := hs.initialDensityProperties
  have hs1 := hadm.twenty_le_initialDepth; have hA := hadm.one_le_lengthOffset; have hs3 := hadm.initialDepth_add_two_le_terminalDepth; have hl0 := hadm.hundred_mul_terminalDepth_add_lengthOffset_le
  have hl4 : 4 ≤ l := by linarith
  have hl' : P.baseModulus / 2 < l := by linarith
  have hPun := hpun l (by linarith)
  set U : Set ℂ := {y | y ≠ 0 ∧ Real.exp (-l) * ‖y + 1‖ < 2 * ‖y - 1‖} with hUdef
  have hUo : IsOpen U := by
    have h1 : IsOpen {y : ℂ | Real.exp (-l) * ‖y + 1‖ < 2 * ‖y - 1‖} :=
      isOpen_lt (continuous_const.mul (continuous_id.add continuous_const).norm)
        (continuous_const.mul (continuous_id.sub continuous_const).norm)
    exact (isOpen_ne (x := (0 : ℂ))).inter h1
  have hXX : ∀ y ∈ U, y ≠ 1 ∧ -l < logNorm (localCoordAtOne y) ∧ (2 * Real.exp (-(2 * l)) < ‖localCoordAtOne y‖ ∨ y = -1) := by
    intro y hyU
    obtain ⟨hy0', hy⟩ := hyU
    have hy1 : y ≠ 1 := by
      rintro rfl; norm_num at hy; linarith [Real.exp_pos (-l)]
    refine ⟨hy1, ?_⟩
    by_cases hm : y = -1
    · subst hm
      have : localCoordAtOne (-1) = 0 := by simp [localCoordAtOne]
      rw [this]; simp [logNorm]; linarith
    · have hp : 0 < ‖y + 1‖ := norm_pos_iff.2 (fun h => hm (by linear_combination h))
      have hn : ‖localCoordAtOne y‖ = 2 * ‖y - 1‖ / ‖y + 1‖ := by
        unfold localCoordAtOne; rw [norm_div, norm_mul]; simp
      have hgt : Real.exp (-l) < ‖localCoordAtOne y‖ := by rw [hn, lt_div_iff₀ hp]; linarith
      have hXn : localCoordAtOne y ≠ 0 := fun h => by rw [h, norm_zero] at hgt; linarith [Real.exp_pos (-l)]
      refine ⟨?_, Or.inl ?_⟩
      · unfold logNorm; rw [← Real.log_exp (-l)]; exact Real.log_lt_log (Real.exp_pos _) hgt
      · refine lt_trans ?_ hgt
        have e : Real.exp (-(2 * l)) * Real.exp l = Real.exp (-l) := by
          rw [← Real.exp_add]; congr 1; ring
        have h2 : 2 < Real.exp l := by linarith [Real.add_one_le_exp l]
        nlinarith [Real.exp_pos (-(2 * l))]
  have hinv : ∀ y ∈ U, twistCoordInv l y ∈ puncturedDisc l ∧ twistCoordOfLog l (twistCoordInv l y) = y ∧ ‖twistCoordInv l y‖ < 1 := by
    intro y hyU
    obtain ⟨hy1, -, hor⟩ := hXX y hyU
    obtain ⟨W, hW1, hWp, hWy⟩ := hPun.exists_twistCoordOfLog_eq y hor hy1
    have hWD : W ∈ puncturedDisc l := ⟨by linarith, hWp⟩
    have h := Function.invFunOn_pos (f := twistCoordOfLog l) (s := puncturedDisc l) ⟨W, hWD, hWy⟩
    have heq : twistCoordInv l y = W := hPun.twistCoordOfLog_injOn h.1 hWD (h.2.trans hWy.symm)
    exact ⟨h.1, h.2, heq ▸ hW1⟩
  have hSf : ∀ y ∈ U, twistCoordInv l y ∈ offPunctures l := by
    intro y hyU
    obtain ⟨hD, hv, h1⟩ := hinv y hyU
    have hr := latticeReduce_eq_self_of_norm_lt_two hath hl4 (y := twistCoordInv l y) (by linarith)
    obtain ⟨-, -, -, hz, -⟩ := hPun.analyticAt_twistCoordOfLog (twistCoordInv l y) hD.1 hD.2
    show latticeReduce l (twistCoordInv l y) ≠ puncturePos l ∧ latticeReduce l (twistCoordInv l y) ≠ -puncturePos l
    rw [hr]
    refine ⟨fun h => hyU.1 ?_, hD.2⟩
    rw [← hv]; exact hz.2 h
  have hid : ∀ y ∈ U, basePotentialNeck P.constants t (scaleOfModulus P.constants l) (conj y) =
      initialDensity P.constants l t (twistCoordInv l y) - 2 * logNorm (deriv (twistCoordOfLog l) (twistCoordInv l y)) := by
    intro y hyU
    obtain ⟨hD, hv, h1⟩ := hinv y hyU
    obtain ⟨-, hlgX, -⟩ := hXX y hyU
    have hS := hSf y hyU
    have h65 : -(6 / 5 * l) < logNorm (localCoordAtOne (twistCoordOfLog l (twistCoordInv l y))) := by rw [hv]; linarith
    have := hU.initialDensity_eq_basePotentialNeck_of_near_zero l t hl' (twistCoordInv l y) hS h1 (by rw [hv]; linarith) (hU.lt_neg_logNorm_or_eq_zero_of_near_zero l hl' (twistCoordInv l y) hS h1 h65)
    rw [this, hv]; ring
  have hy0U : y0 ∈ U := ⟨hy0, hX⟩
  obtain ⟨hD0, hv0, h10⟩ := hinv y0 hy0U
  have hDo : IsOpen (puncturedDisc l) := (isOpen_lt continuous_norm continuous_const).inter isOpen_ne
  have hIA := analyticAt_invFunOn_and_deriv_of_injOn hDo hPun.twistCoordOfLog_injOn (fun b hb => ⟨(hPun.analyticAt_twistCoordOfLog b hb.1 hb.2).1, (hPun.analyticAt_twistCoordOfLog b hb.1 hb.2).2.1⟩)
    (twistCoordInv l y0) hD0
  have hanV : AnalyticAt ℂ (twistCoordInv l) y0 := by have := hIA.1; rw [hv0] at this; exact this
  have hdV : deriv (twistCoordInv l) y0 = (deriv (twistCoordOfLog l) (twistCoordInv l y0))⁻¹ := by
    have := hIA.2.1; rw [hv0] at this; exact this
  have hdn : deriv (twistCoordOfLog l) (twistCoordInv l y0) ≠ 0 := (hPun.analyticAt_twistCoordOfLog _ hD0.1 hD0.2).2.1
  have hanW : AnalyticAt ℂ (twistCoordOfLog l) (twistCoordInv l y0) := (hPun.analyticAt_twistCoordOfLog _ hD0.1 hD0.2).1
  have hdV' : deriv (twistCoordInv l) y0 ≠ 0 := by rw [hdV]; exact inv_ne_zero hdn
  have hanH : AnalyticAt ℂ (fun y => deriv (twistCoordOfLog l) (twistCoordInv l y)) y0 := hanW.deriv.comp hanV
  have hbeW : t * (P.constants.lengthOffset + cuspDepth P.constants l (twistCoordInv l y0)) < 1 := by
    unfold cuspDepth; rw [latticeReduce_eq_self_of_norm_lt_two hath hl4 (by linarith : ‖twistCoordInv l y0‖ < 2)]
    split_ifs
    · rwa [hv0]
    · simpa using hb0
  have hS0 := hSf y0 hy0U
  have hsmU : IsSmoothNear (initialDensity P.constants l t) (twistCoordInv l y0) := isSmoothNear_initialDensity P hU hl' hS0 (by rwa [abs_of_nonneg ht.1])
  have hpos := hs.traceSecondDerivInitialDensity_pos t l ht hl (twistCoordInv l y0) hS0 hbeW
  have he : g =ᶠ[𝓝 y0] fun y => (fun y => initialDensity P.constants l t (twistCoordInv l y) - 2 * logNorm (deriv (twistCoordOfLog l) (twistCoordInv l y))) y +
      (fun _ => c0) y := by
    filter_upwards [hg, hUo.mem_nhds hy0U] with y h1 h2
    rw [h1, hid y h2]
  rw [traceSecondDeriv_congr he]
  have s1 : IsSmoothNear (fun y => initialDensity P.constants l t (twistCoordInv l y)) y0 := isSmoothNear_comp hsmU (isSmoothNear_of_analyticAt hanV)
  obtain ⟨s2, l2⟩ := isSmoothNear_and_traceSecondDeriv_logNorm_eq_zero hanH hdn
  have s12 : IsSmoothNear (fun y => initialDensity P.constants l t (twistCoordInv l y) - 2 * logNorm (deriv (twistCoordOfLog l) (twistCoordInv l y))) y0 := isSmoothNear_sub s1 s2
  rw [(hL.out.traceSecondDeriv_add_sub s12 (isSmoothNear_const c0 y0)).1, hL.out.traceSecondDeriv_const, add_zero, (hL.out.traceSecondDeriv_add_sub s1 s2).2, l2, sub_zero,
    (hL.out.traceSecondDeriv_comp_analyticAt hanV hsmU).1]
  exact mul_pos (pow_pos (norm_pos_iff.2 hdV') 2) hpos

end

lemma neighbourDepth_horizontalNeg_zero (c : ConstantChoice) (w : ℂ) : c.neighbourDepth .horizontalNeg 0 w = smoothRamp c.initialDepth (-2 * logNorm w) := by simp [ConstantChoice.neighbourDepth, endDepth, isVertical]
lemma neighbourDepth_horizontalNeg_one (c : ConstantChoice) (w : ℂ) : c.neighbourDepth .horizontalNeg 1 w = smoothRamp c.initialDepth (2 * logNorm w) := by simp [ConstantChoice.neighbourDepth, endDepth, isVertical]
lemma neighbourDepth_horizontalNeg_two (c : ConstantChoice) (w : ℂ) : c.neighbourDepth .horizontalNeg 2 w = smoothRamp c.initialDepth (-logNorm (localCoordAtOne w)) := by simp [ConstantChoice.neighbourDepth, endDepth, isVertical]

lemma basePotentialNeck_zero_eq_basePotential (c : ConstantChoice) (hA : c.lengthOffset ≠ 0) (t : ℝ) (w : ℂ) (h0 : c.neighbourDepth .horizontalNeg 0 w = 0) (h1 : c.neighbourDepth .horizontalNeg 1 w = 0) :
    basePotentialNeck c t 0 w = c.basePotential 0 .horizontalNeg w := by
  simp only [basePotentialNeck, ConstantChoice.basePotential, Fin.sum_univ_three, h0, h1, selfInteractionTerm_apply_zero _ _ hA]
  simp [cornerInTriangle]
  ring

end MonopoleEquations.NeckPotentialPositivity

namespace MonopoleEquations.ConjugateBasePotentialPositivity
open MonopoleEquations.ThickPuncturedDiscCharts MonopoleEquations.InitialDensityTraceSecondDeriv MonopoleEquations.NeckPotentialPositivity

def StrictlySubharmonicBasePotentialOffZeroOne (c : ConstantChoice) : Prop := ∀ D (w : ℂ), w ≠ 0 → w ≠ 1 → 0 < Laplacian.laplacian (fun w : ℂ => c.basePotential 0 D w) w

theorem traceSecondDeriv_basePotentialConj_pos (P : LengthIndependentData) (b : ℝ) (hs : P.StandardHypotheses) (hbp : StrictlySubharmonicBasePotentialOffZeroOne P.constants) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) (hprof : ProfileFunctionProperties)
    (hca : MonopoleEquations.SurfaceDegenerationHypotheses.CarriesHolomorphicallySpec) (hlap : TraceSecondDerivRules) : ∀ q ∈ compactDomain P b, 0 < traceSecondDeriv (fun y => basePotentialConj P.constants (q.1, y)) q.2 := by
  have : Fact ProfileFunctionProperties := ⟨hprof⟩
  have : Fact TraceSecondDerivRules := ⟨hlap⟩
  rintro ⟨⟨t, s⟩, y0⟩ ⟨⟨ht0, htl, htb, hs0, hsl⟩, hy1, hy2, hy3⟩
  have hadm := hs.isAdmissible
  have hs1 := hadm.twenty_le_initialDepth; have hA := hadm.one_le_lengthOffset; have hs3 := hadm.initialDepth_add_two_le_terminalDepth; have hl0 := hadm.hundred_mul_terminalDepth_add_lengthOffset_le
  have hy0 : y0 ≠ 0 := by intro h; rw [h, norm_zero] at hy1; linarith [Real.exp_pos (-logRadiusBound P b)]
  have hy01 : y0 ≠ 1 := by intro h; rw [h] at hy3; norm_num at hy3; linarith [Real.exp_pos (-P.thickRadius)]
  have ha4 : P.thickRadius < P.baseModulus := by unfold LengthIndependentData.thickRadius; linarith
  have hlg : |logNorm y0| ≤ logRadiusBound P b := by
    rw [abs_le]; unfold logNorm; constructor
    · rw [← Real.log_exp (-logRadiusBound P b)]; exact Real.log_le_log (Real.exp_pos _) hy1
    · rw [← Real.log_exp (logRadiusBound P b)]; exact Real.log_le_log (norm_pos_iff.2 hy0) hy2
  have hX0 : 0 < 2 * P.baseModulus + 2 * P.constants.lengthOffset := by linarith
  have htlA : ∀ x, x ≤ scaleOfModulus P.constants P.baseModulus → x * (2 * P.baseModulus + 2 * P.constants.lengthOffset) ≤ 1 := by
    intro x hx
    calc x * (2 * P.baseModulus + 2 * P.constants.lengthOffset) ≤ (2 * P.baseModulus + 2 * P.constants.lengthOffset)⁻¹ * (2 * P.baseModulus + 2 * P.constants.lengthOffset) :=
          mul_le_mul_of_nonneg_right hx hX0.le
      _ = 1 := inv_mul_cancel₀ hX0.ne'
  have ht1 := htlA t htl
  have hsmall : t ≤ 1 / 100 := by nlinarith
  have hbA : t * (P.constants.lengthOffset + 2 * logRadiusBound P b) < 1 := by
    unfold logRadiusBound
    rcases le_total b (P.constants.initialDepth + 1) with h | h
    · rw [max_eq_right h]
      have : t * (P.constants.lengthOffset + P.constants.initialDepth + 3) ≤ t * (P.baseModulus + P.constants.lengthOffset) := mul_le_mul_of_nonneg_left (by linarith) ht0
      nlinarith
    · rw [max_eq_left h]; nlinarith
  have hb1 : t * (P.constants.lengthOffset + P.constants.triangularEndDepthSum .horizontalNeg (conj y0)) < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith [triangularEndDepthSum_conj_le_two_mul_abs_logNorm P.constants (by linarith) y0]) ht0) hbA
  have hlogR : 0 ≤ logRadiusBound P b := le_trans (abs_nonneg _) hlg
  have hb0 : t * P.constants.lengthOffset < 1 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) ht0) hbA
  have hXl : ∀ l, P.thickRadius < l → Real.exp (-l) * ‖y0 + 1‖ < 2 * ‖y0 - 1‖ := by
    intro l hl
    rcases eq_or_lt_of_le (norm_nonneg (y0 + 1)) with h | h
    · rw [← h, mul_zero]; have := norm_pos_iff.2 (sub_ne_zero.2 hy01); linarith
    · calc _ < Real.exp (-P.thickRadius) * ‖y0 + 1‖ := mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (by linarith)) h
        _ ≤ _ := hy3
  have hTm : P.InScaleRange t := ⟨ht0, htl⟩
  show 0 < traceSecondDeriv (fun y => basePotentialNeck P.constants t s (conj y)) y0
  rcases eq_or_lt_of_le hs0 with h0 | hpos
  · subst h0
    by_cases hsm : 2 * |logNorm y0| < P.constants.initialDepth
    · have hc : ContinuousAt (fun y => 2 * |logNorm y|) y0 :=
        continuousAt_const.mul (contDiffAt_logNorm hy0).continuousAt.abs
      have e1 : (fun y => basePotentialNeck P.constants t 0 (conj y)) =ᶠ[𝓝 y0] fun y => P.constants.basePotential 0 .horizontalNeg (conj y) := by
        filter_upwards [hc.eventually (gt_mem_nhds hsm)] with y hy
        have hab := abs_lt.1 (show |logNorm y| < P.constants.initialDepth / 2 by linarith)
        refine basePotentialNeck_zero_eq_basePotential P.constants (by linarith) t _ ?_ ?_
        · rw [neighbourDepth_horizontalNeg_zero, logNorm_conj]; exact smoothRamp_eq_zero_of_le (by linarith)
        · rw [neighbourDepth_horizontalNeg_one, logNorm_conj]; exact smoothRamp_eq_zero_of_le (by linarith)
      rw [traceSecondDeriv_congr e1, (hlap.traceSecondDeriv_comp_conj (P.constants.basePotential 0 .horizontalNeg) y0).1, ← hca.traceIteratedFDeriv_eq_traceSecondDeriv]
      refine hbp .horizontalNeg (conj y0) (by simpa using hy0) ?_
      intro h; apply hy01
      have := congrArg conj h; simpa using this
    · push Not at hsm
      have hbig : ‖y0‖ < 1 / 3 ∨ 3 < ‖y0‖ := by
        have h10 : 10 ≤ |logNorm y0| := by linarith
        have e10 : (11 : ℝ) ≤ Real.exp 10 := by linarith [Real.add_one_le_exp (10 : ℝ)]
        rcases le_abs.1 h10 with h | h
        · right; have := exp_le_norm_of_le_logNorm hy0 h; linarith
        · left
          have := norm_le_exp_of_logNorm_le hy0 (show logNorm y0 ≤ -10 by linarith)
          have e : Real.exp (-10) * Real.exp 10 = 1 := by rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos (-10)]
      have hev : ∀ᶠ y in 𝓝 y0, ‖y‖ < 1 / 3 ∨ 3 < ‖y‖ :=
        ((isOpen_lt continuous_norm continuous_const).union (isOpen_lt continuous_const continuous_norm)).mem_nhds hbig
      have e2 : (fun y => basePotentialNeck P.constants t 0 (conj y)) =ᶠ[𝓝 y0] fun y => basePotentialNeck P.constants t (scaleOfModulus P.constants P.baseModulus) (conj y) +
          (selfInteractionTerm P.constants.lengthOffset 0 0 + farInteractionTerm P.constants.lengthOffset 0 0 - selfInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants P.baseModulus) 0 - farInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants P.baseModulus) 0) := by
        filter_upwards [hev] with y hy
        have hc : ‖conj y‖ < 1 / 3 ∨ 3 < ‖conj y‖ := by simpa using hy
        have h2 : P.constants.neighbourDepth .horizontalNeg 2 (conj y) = 0 := by
          rw [neighbourDepth_horizontalNeg_two]; apply smoothRamp_eq_zero_of_le
          have : 0 ≤ logNorm (localCoordAtOne (conj y)) := Real.log_nonneg (one_le_norm_localCoordAtOne_of_far hc)
          linarith
        unfold basePotentialNeck; rw [h2]; ring
      exact traceSecondDeriv_pos_of_eventuallyEq_basePotentialNeck P hs hpun hath le_rfl hTm hy0 (hXl _ ha4) hb1 hb0 e2
  · have hLs : scaleOfModulus P.constants (modulusOfScale P.constants s) = s := by
      unfold scaleOfModulus modulusOfScale; field_simp; ring
    have hs1' := htlA s hsl
    have hl : P.baseModulus ≤ modulusOfScale P.constants s := by
      unfold modulusOfScale
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; nlinarith
    refine traceSecondDeriv_pos_of_eventuallyEq_basePotentialNeck P hs hpun hath hl hTm hy0 (hXl _ (by linarith)) hb1 hb0 (c0 := 0) ?_
    exact Eventually.of_forall fun y => by simp [hLs]

end MonopoleEquations.ConjugateBasePotentialPositivity
