import MonopoleEquations.CuspNeckDensities.InitialDensityCuspReduction
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.PotentialSmoothness
noncomputable section
namespace MonopoleEquations.PeriodicInitialDensity

lemma contDiff_smoothRamp (a : ℝ) : ContDiff ℝ ∞ (smoothRamp a) := by
  show ContDiff ℝ ∞ (fun s => s * smoothStep (s - a))
  exact contDiff_id.mul (contDiff_smoothStep.comp (contDiff_id.sub contDiff_const))

lemma contDiffAt_pantsLogDensity {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1) : ContDiffAt ℝ ∞ pantsLogDensity w := by
  show ContDiffAt ℝ ∞ (fun w : ℂ => Real.log ((1 + ‖w‖ ^ 2 + ‖w - 1‖ ^ 2) / 2) - 2 * logNorm (w * (w - 1))) w
  have hn : ContDiff ℝ ∞ (fun w : ℂ => (1 + ‖w‖ ^ 2 + ‖w - 1‖ ^ 2) / 2) := by
    have a := contDiff_norm_sq ℝ (E := ℂ) (n := ∞)
    exact ((contDiff_const.add a).add (a.comp (contDiff_id.sub contDiff_const))).div_const _
  have hpos : 0 < (1 + ‖w‖ ^ 2 + ‖w - 1‖ ^ 2) / 2 := by positivity
  refine ((Real.contDiffAt_log.2 hpos.ne').comp w hn.contDiffAt).sub (contDiffAt_const.mul ?_)
  have hm : ContDiff ℝ ∞ (fun w : ℂ => w * (w - 1)) := contDiff_id.mul (contDiff_id.sub contDiff_const)
  have hl : ContDiffAt ℝ ∞ (fun w : ℂ => logNorm (w * (w - 1))) w :=
    ContDiffAt.comp (g := logNorm) (f := fun w : ℂ => w * (w - 1)) w (contDiffAt_logNorm (mul_ne_zero h0 (sub_ne_zero.2 h1)))
      hm.contDiffAt
  exact hl

lemma contDiffAt_localCoordAtOne {w : ℂ} (h : w + 1 ≠ 0) : ContDiffAt ℝ ∞ localCoordAtOne w := by
  have : ContDiffAt ℂ ∞ (fun w : ℂ => 2 * (w - 1) / (w + 1)) w :=
    (contDiffAt_const.mul (contDiffAt_id.sub contDiffAt_const)).div (contDiffAt_id.add contDiffAt_const) h
  exact this.restrict_scalars ℝ

lemma neighbourDepth_two_eq_zero_of_near_neg_one {c : ConstantChoice} (hc : AdmissibleConstants c) {D : TubeFace} (hD : isVertical D = false) {v : ℂ} (hv : ‖v + 1‖ < 1 / 2) :
    c.neighbourDepth D 2 v = 0 := by
  rw [neighbourDepth_two_of_not_isVertical hD]; apply smoothRamp_of_le
  by_cases h : v + 1 = 0
  · rw [localCoordAtOne, h, div_zero]; simp [logNorm]; linarith [hc.twenty_le_initialDepth]
  · have e : 3 / 2 < ‖v - 1‖ := by
      have := norm_sub_le (v + 1) (v - 1)
      rw [show v + 1 - (v - 1) = 2 by ring] at this; simp at this; linarith
    have : 1 ≤ ‖localCoordAtOne v‖ := by
      rw [localCoordAtOne, norm_div, norm_mul, le_div_iff₀ (norm_pos_iff.2 h)]; simp; linarith
    have := Real.log_nonneg this
    simp only [logNorm]; linarith [hc.twenty_le_initialDepth]

lemma contDiffAt_neighbourDepth {c : ConstantChoice} (hc : AdmissibleConstants c) {D : TubeFace} (hD : isVertical D = false) (j : Fin 3) {w : ℂ} (h0 : w ≠ 0)
    (h1 : w ≠ 1) : ContDiffAt ℝ ∞ (c.neighbourDepth D j) w := by
  fin_cases j
  · show ContDiffAt ℝ ∞ (c.neighbourDepth D 0) w
    rw [show c.neighbourDepth D 0 = fun w => smoothRamp c.initialDepth (-2 * logNorm w) from funext (neighbourDepth_zero_of_not_isVertical hD)]
    exact (contDiff_smoothRamp _).contDiffAt.comp w (contDiffAt_const.mul (contDiffAt_logNorm h0))
  · show ContDiffAt ℝ ∞ (c.neighbourDepth D 1) w
    rw [show c.neighbourDepth D 1 = fun w => smoothRamp c.initialDepth (2 * logNorm w) from funext (neighbourDepth_one_of_not_isVertical hD)]
    exact (contDiff_smoothRamp _).contDiffAt.comp w (contDiffAt_const.mul (contDiffAt_logNorm h0))
  · show ContDiffAt ℝ ∞ (c.neighbourDepth D 2) w
    by_cases hw : w + 1 = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have : ∀ᶠ v in 𝓝 w, ‖v + 1‖ < 1 / 2 := by
        have hc' : ContinuousAt (fun v : ℂ => ‖v + 1‖) w := by fun_prop
        exact hc'.eventually_lt continuousAt_const (by rw [hw]; norm_num)
      filter_upwards [this] with v hv
      exact neighbourDepth_two_eq_zero_of_near_neg_one hc hD hv
    · rw [show c.neighbourDepth D 2 = fun w => smoothRamp c.initialDepth (-logNorm (localCoordAtOne w)) from funext (neighbourDepth_two_of_not_isVertical hD)]
      have hX : localCoordAtOne w ≠ 0 := by
        rw [localCoordAtOne]; exact div_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.2 h1)) hw
      exact (contDiff_smoothRamp _).contDiffAt.comp w ((contDiffAt_logNorm hX).comp w (contDiffAt_localCoordAtOne hw)).neg

lemma neighbourDepth_nonneg {c : ConstantChoice} (hc : AdmissibleConstants c) (D : TubeFace) (j : Fin 3) (w : ℂ) : 0 ≤ c.neighbourDepth D j w :=
  smoothRamp_nonneg (by linarith [hc.twenty_le_initialDepth])

lemma contDiffAt_smoothStep_mul_pantsEndLogDensity {c : ConstantChoice} (hc : AdmissibleConstants c) {D : TubeFace} (hD : isVertical D = false) (j : Fin 3) {w : ℂ} (h0 : w ≠ 0)
    (h1 : w ≠ 1) : ContDiffAt ℝ ∞ (fun w => smoothStep (c.neighbourDepth D j w - c.terminalDepth) * pantsEndLogDensity D j w) w := by
  by_cases h : c.neighbourDepth D j w < c.terminalDepth
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(contDiffAt_neighbourDepth hc hD j h0 h1).continuousAt.eventually_lt continuousAt_const h] with v hv
    simp [smoothStep_of_nonpos (by linarith : c.neighbourDepth D j v - c.terminalDepth ≤ 0)]
  · have hne : c.neighbourDepth D j w ≠ 0 := ne_of_gt (by linarith [hc.initialDepth_add_two_le_terminalDepth, hc.twenty_le_initialDepth])
    have hbd : endDepth D j w ≠ 0 := by
      intro hb; apply hne; simp [ConstantChoice.neighbourDepth, hb, smoothRamp]
    exact (contDiff_smoothStep.contDiffAt.comp w ((contDiffAt_neighbourDepth hc hD j h0 h1).sub contDiffAt_const)).mul
      (contDiffAt_pantsEndLogDensity_of_endCoordinate_ne_zero (contDiffAt_pantsLogDensity h0 h1) (endCoordinate_ne_zero_of_endDepth_ne_zero hbd))

lemma contDiffAt_comp_snd {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} {x : E} {y : F} (h : ContDiffAt ℝ ∞ g y) : ContDiffAt ℝ ∞ (fun z : E × F => g z.2) (x, y) :=
  h.comp (x, y) contDiffAt_snd

lemma contDiffAt_basePotential_uncurry {c : ConstantChoice} (hc : AdmissibleConstants c) (hP : ProfileFunctionProperties) {D : TubeFace} (hD : isVertical D = false) {t : ℝ} {w : ℂ} (h0 : w ≠ 0)
    (h1 : w ≠ 1) (hj : ∀ j, |t * c.lengthOffset| < 1 ∧ |t * (c.lengthOffset + c.neighbourDepth D j w)| < 1) :
    ContDiffAt ℝ ∞ (fun z : ℝ × ℂ => c.basePotential z.1 D z.2) (t, w) := by
  show ContDiffAt ℝ ∞ (fun z : ℝ × ℂ => pantsLogDensity z.2 + ∑ j, (-(smoothStep (c.neighbourDepth D j z.2 - c.terminalDepth) * pantsEndLogDensity D j z.2) +
    selfInteractionTerm c.lengthOffset z.1 (c.neighbourDepth D j z.2) + if cornerInTriangle D j then 0 else farInteractionTerm c.lengthOffset z.1 (c.neighbourDepth D j z.2))) (t, w)
  refine (contDiffAt_comp_snd (contDiffAt_pantsLogDensity h0 h1)).add (ContDiffAt.sum fun j _ => ?_)
  obtain ⟨hG, hF⟩ := contDiffAt_selfInteractionTerm_and_farInteractionTerm_comp hP (contDiffAt_neighbourDepth hc hD j h0 h1) (by linarith [hc.one_le_lengthOffset])
    (by linarith [hc.one_le_lengthOffset, neighbourDepth_nonneg hc D j w]) (hj j).1 (hj j).2
  refine ((contDiffAt_comp_snd (contDiffAt_smoothStep_mul_pantsEndLogDensity hc hD j h0 h1)).neg.add hG).add ?_
  by_cases ht : cornerInTriangle D j = true
  · simp only [ht, ↓reduceIte]; exact contDiffAt_const
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]; exact hF

def densityWithFreeParams (c : ConstantChoice) (z : ℝ × ℝ × ℂ) : ℝ := pantsLogDensity z.2.2 + ∑ j : Fin 3, (-(smoothStep (c.neighbourDepth .horizontalNeg j z.2.2 - c.terminalDepth) * pantsEndLogDensity .horizontalNeg j z.2.2) +
  if j = 2 then selfInteractionTerm c.lengthOffset z.2.1 (c.neighbourDepth .horizontalNeg j z.2.2) + farInteractionTerm c.lengthOffset z.2.1 (c.neighbourDepth .horizontalNeg j z.2.2) else selfInteractionTerm c.lengthOffset z.1 (c.neighbourDepth .horizontalNeg j z.2.2))

lemma basePotentialNeck_eq_densityWithFreeParams (c : ConstantChoice) (t t' : ℝ) (w : ℂ) : basePotentialNeck c t t' w = densityWithFreeParams c (t, t', w) := by
  simp [basePotentialNeck, densityWithFreeParams, ConstantChoice.basePotential, Fin.sum_univ_three, cornerInTriangle]; ring

lemma contDiffAt_densityWithFreeParams {c : ConstantChoice} (hc : AdmissibleConstants c) (hP : ProfileFunctionProperties) {t t' : ℝ} {w : ℂ} (h0 : w ≠ 0) (h1 : w ≠ 1)
    (ht : |t * c.lengthOffset| < 1) (ht0 : |t * (c.lengthOffset + c.neighbourDepth .horizontalNeg 0 w)| < 1) (ht1 : |t * (c.lengthOffset + c.neighbourDepth .horizontalNeg 1 w)| < 1)
    (ht' : |t' * c.lengthOffset| < 1) (ht2 : |t' * (c.lengthOffset + c.neighbourDepth .horizontalNeg 2 w)| < 1) :
    ContDiffAt ℝ ∞ (densityWithFreeParams c) (t, t', w) := by
  have hD : isVertical .horizontalNeg = false := rfl
  unfold densityWithFreeParams
  refine ((contDiffAt_pantsLogDensity h0 h1).comp (t, t', w) (contDiffAt_snd.comp _ contDiffAt_snd)).add (ContDiffAt.sum fun j _ => ?_)
  have hcut : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × ℂ => smoothStep (c.neighbourDepth .horizontalNeg j z.2.2 - c.terminalDepth) * pantsEndLogDensity .horizontalNeg j z.2.2) (t, t', w) :=
    (contDiffAt_smoothStep_mul_pantsEndLogDensity hc hD j h0 h1).comp (t, t', w) (contDiffAt_snd.comp _ contDiffAt_snd)
  refine hcut.neg.add ?_
  by_cases hj : j = 2
  · subst hj
    simp only [↓reduceIte]
    obtain ⟨hG, hF⟩ := contDiffAt_selfInteractionTerm_and_farInteractionTerm_comp hP (contDiffAt_neighbourDepth hc hD 2 h0 h1) (by linarith [hc.one_le_lengthOffset])
      (by linarith [hc.one_le_lengthOffset, neighbourDepth_nonneg hc .horizontalNeg 2 w]) ht' ht2
    exact (hG.add hF).comp (t, t', w) contDiffAt_snd
  · simp only [hj, ↓reduceIte]
    have hj' : |t * (c.lengthOffset + c.neighbourDepth .horizontalNeg j w)| < 1 := by
      fin_cases j
      · exact ht0
      · exact ht1
      · exact absurd rfl hj
    obtain ⟨hG, -⟩ := contDiffAt_selfInteractionTerm_and_farInteractionTerm_comp (E := ℝ × ℂ) (x := (t', w)) (h := fun p => c.neighbourDepth .horizontalNeg j p.2) hP
      (ContDiffAt.comp (g := c.neighbourDepth .horizontalNeg j) (f := fun p : ℝ × ℂ => p.2) (t', w) (contDiffAt_neighbourDepth hc hD j h0 h1) contDiffAt_snd)
      (by linarith [hc.one_le_lengthOffset])
      (by linarith [hc.one_le_lengthOffset, neighbourDepth_nonneg hc .horizontalNeg j w]) ht hj'
    exact hG

end MonopoleEquations.PeriodicInitialDensity
