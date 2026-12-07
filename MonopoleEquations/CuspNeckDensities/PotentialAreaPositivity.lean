import MonopoleEquations.CuspNeckDensities.TraceSecondDerivPositivityFromBounds
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.BubbleGluing MonopoleEquations.InitialDensityTraceSecondDeriv

theorem eventuallyPotentialAreaPos [hE : Fact EventuallyQualitativeConditions] [hUA : Fact PotentialAreaRegularOfAdmissible] [hPun : Fact PunctureEstimatesHold] [hAth : Fact TwoArtanhHalfProperties]
    [Fact TraceSecondDerivRules] [Fact ProfileFunctionProperties] [hB : Fact BasePotentialStrictlySubharmonic] : EventuallyPotentialAreaPos := by
  unfold EventuallyPotentialAreaPos EventuallyInChoiceOrder
  filter_upwards [hB.out, hE.out] with c hBc hEc
  intro tw G Gi ρ ψ sm a b d e
  have hE' := hEc tw G Gi ρ ψ sm a b d e
  have hPc : ∀ᶠ P in sequentialChoiceFilter c tw G Gi ρ ψ sm, P.constants = c := by
    rw [eventually_sequentialChoiceFilter_iff]
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => rfl
  by_cases hc : 1 ≤ c.lengthOffset ∧ 20 ≤ c.initialDepth ∧ c.initialDepth + 2 ≤ c.terminalDepth
  swap
  · filter_upwards [hE', hPc] with P hadm hP
    exact absurd ⟨hP ▸ hadm.one_le_lengthOffset, hP ▸ hadm.twenty_le_initialDepth, hP ▸ hadm.initialDepth_add_two_le_terminalDepth⟩ hc
  obtain ⟨hA, hs1, hs3⟩ := hc
  obtain ⟨cf, hcf, hfar⟩ := hAth.out.exists_pos_le_norm_localCoordAtOne_exp
  set δ := min (cf / 2) (Real.exp (-(c.terminalDepth + 2)) / 2) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  obtain ⟨t1, ht1, h23⟩ := exists_traceSecondDeriv_faceBaseDensity_pos c (by linarith) (by linarith) (by linarith) .horizontalDeck rfl (hBc .horizontalDeck) hδ
  obtain ⟨t2, ht2, h13⟩ := exists_traceSecondDeriv_faceBaseDensity_pos c (by linarith) (by linarith) (by linarith) .horizontalNeg rfl (hBc .horizontalNeg) hδ
  set t0 := min t1 t2 with ht0def
  have ht0 : 0 < t0 := lt_min ht1 ht2
  set L := max (1 / (2 * t0)) ((Real.exp c.terminalDepth + 2) / δ) with hLdef
  have hL : ∀ᶠ P in sequentialChoiceFilter c tw G Gi ρ ψ sm, L ≤ P.baseModulus := by
    rw [eventually_sequentialChoiceFilter_iff]
    filter_upwards [eventually_ge_atTop L] with l0 hl0
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => hl0
  filter_upwards [hE', hPc, hL] with P hadm hP hl
  subst hP
  have hl1 : 1 / (2 * t0) ≤ P.baseModulus := le_trans (le_max_left _ _) hl
  have hl2 : (Real.exp P.constants.terminalDepth + 2) / δ ≤ P.baseModulus := le_trans (le_max_right _ _) hl
  have hl0p : 0 < P.baseModulus := lt_of_lt_of_le (by positivity) hl1
  have hδa : 2 * δ ≤ Real.exp (-(P.constants.terminalDepth + 2)) := by
    have := min_le_right (cf / 2) (Real.exp (-(P.constants.terminalDepth + 2)) / 2); linarith
  have hδb : 2 * δ ≤ cf := by
    have := min_le_left (cf / 2) (Real.exp (-(P.constants.terminalDepth + 2)) / 2); linarith
  refine traceSecondDerivInitialDensityPos_of_bounds P hadm (hUA.out P hadm) hPun.out hAth.out hδ hδa hδb hfar
    (fun s s' a b c d => h23 s s' a (b.trans (min_le_left _ _)) c (d.trans (min_le_left _ _)))
    (fun s s' a b c d => h13 s s' a (b.trans (min_le_right _ _)) c (d.trans (min_le_right _ _))) ?_ ?_
  · unfold scaleOfModulus
    rw [inv_le_comm₀ (by linarith) ht0]
    have : t0⁻¹ = 2 * (1 / (2 * t0)) := by field_simp
    rw [this]; linarith
  · rw [div_le_iff₀ hδ] at hl2
    rw [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _)]
    have h1 := Real.add_one_le_exp (3 / 2 * P.baseModulus)
    nlinarith

instance instFactPotentialAreaPos
    [Fact EventuallyQualitativeConditions] [Fact PotentialAreaRegularOfAdmissible] [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties] [Fact TraceSecondDerivRules] [Fact ProfileFunctionProperties] [Fact BasePotentialStrictlySubharmonic] :
    Fact EventuallyPotentialAreaPos := ⟨eventuallyPotentialAreaPos⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
