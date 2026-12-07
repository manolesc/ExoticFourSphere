import MonopoleEquations.CuspNeckDensities.MaxWithCuspDensityPositiveTrace
import MonopoleEquations.CuspNeckDensities.DepthSublevelSet
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspDensityMaxSubsolution
open MonopoleEquations MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing MonopoleEquations.DensityPositivity MonopoleEquations.LatticeNeckDensityPositivity

variable {P : LengthIndependentData}

theorem hasLocalEndModel_of_endRegionHypotheses (h : EndRegionHypotheses P) : P.HasLocalEndModel := by
  refine ⟨maxWithCuspDensity P, cuspDepthInCoord P, thickOffPunctures P, parameterDomain P, isOpen_thickOffPunctures h, fun Y hY => hY.1, contDiffOn_cuspDepthInCoord h, isOpen_parameterDomain h, contDiffOn_maxWithCuspDensity h,
    fun q hq => hq.2.2.1, isCompact_cuspDepthInCoord_sublevel h, ?_, ?_⟩
  · intro τ' t h0 h1 ht Y hY ht1
    exact traceSecondDeriv_maxWithCuspDensity_pos h h0 h1 ht hY ht1
  · intro B hB x hY
    refine ⟨?_, fun hx => ⟨cuspDepth_eq_cuspDepthInCoord h hB hY, fun t => density_eq_maxWithCuspDensity h hB hY t⟩⟩
    rw [mem_offPunctures_iff_pointOverCoord_mem h hB hY]
    exact ⟨fun hs => ⟨hY, hs⟩, fun hs => hs.2⟩

def AdmissibleConstants (P : LengthIndependentData) : Prop := 100 * (P.halfBaseModulus + P.bumpRadius + P.sliceParam + 10) ≤ P.baseBound ∧
  (∀ B, P.baseBound - 1 < B → ∀ u, |u| ≤ P.basePuncture / 4 →
    periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B u = (P.halfBaseModulus + B + 2 * P.sliceParam) / π * TubeModelGeometry.arctanSinh (48 * u / P.basePuncture)) ∧
  (∀ B, P.baseBound - 1 < B → ∀ u, periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B (-u) = -periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B u) ∧
  (∀ B, P.baseBound - 1 < B → ∀ u,
    periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B (u + P.halfBaseModulus) = periodicCollarStretch P.basePuncture P.halfBaseModulus P.sliceParam 1 B u + (P.halfBaseModulus + B)) ∧
  (∀ u, P.basePuncture / 48 ≤ u → u ≤ P.halfBaseModulus - P.basePuncture / 48 → quasiPeriodicStep P.basePuncture P.halfBaseModulus u = 1) ∧
  2 * regularizedProfileBound + 2 * harmonicPartBound P.constants P.baseModulus + 2 * Real.log (twoLogCosecantArgBound P) + 2 ≤ P.massConst ∧
  (∃ c0 : ℝ, 0 < c0 ∧ (∀ z : ℂ, P.baseModulus / 8 ≤ ‖z‖ → ‖z‖ ≤ P.baseModulus / 2 + 8 → c0 ≤ traceSecondDeriv (logPoleBump P.transition P.bumpRadius) z) ∧
    ∃ C, (∀ x, deriv (deriv P.smoothing) x ≤ C) ∧ 2 * C / P.sliceParam < c0)

theorem eventuallyInChoiceOrder_admissibleConstants (PA : PunctureEstimatesHold) (UA : LatticeBumpSumProperties) (L : TraceSecondDerivRules) (XA : CollarStretchFamilyProperties) : EventuallyInChoiceOrder AdmissibleConstants := by
  unfold EventuallyInChoiceOrder
  refine Eventually.of_forall fun c tw G Gi ρ ψ sm _ _ hψ hsm => ?_
  rw [eventually_sequentialChoiceFilter_iff]
  filter_upwards [eventually_ge_atTop (100 : ℝ)] with l0 hl0
  obtain ⟨c0, hc0, hc0b⟩ := exists_pos_le_traceSecondDeriv_logPoleBump_of_annulus UA L hψ (R := l0 + 10) (a := l0 / 8) (b := l0 / 2 + 8)
    (by linarith) (by linarith) (by linarith)
  obtain ⟨C, hC⟩ := hsm.deriv_deriv_bddAbove
  have hpun := (PA l0 (by linarith)).puncturePos_bounds
  have hE := Real.exp_pos (-(2 * l0))
  have hE1 : Real.exp (-(2 * l0)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  filter_upwards [eventually_ge_atTop (max 1 (2 * |C| / c0 + 1))] with ss hss
  have hss1 : 1 ≤ ss := le_trans (le_max_left _ _) hss
  have hss2 : 2 * |C| / c0 + 1 ≤ ss := le_trans (le_max_right _ _) hss
  obtain ⟨B1, hB1, -, -, hstt, hxi⟩ := XA (puncturePos l0) (l0 / 2) ss (by linarith [hpun.1]) (by linarith [hpun.2])
    (by linarith) (by linarith)
  filter_upwards [eventually_ge_atTop (2 * regularizedProfileBound + 2 * harmonicPartBound c l0 +
    2 * Real.log (2 * (l0 / 2) + (l0 + 10) + 2 * ss + 10) + 2)] with Mc hMc
  filter_upwards [eventually_ge_atTop (max (B1 + 2) (100 * (l0 / 2 + (l0 + 10) + ss + 10)))] with B0 hB0
  have hB01 : B1 + 2 ≤ B0 := le_trans (le_max_left _ _) hB0
  have hB02 : 100 * (l0 / 2 + (l0 + 10) + ss + 10) ≤ B0 := le_trans (le_max_right _ _) hB0
  refine ⟨hB02, fun B hB u hu => ((hxi 1 B zero_le_one le_rfl (by linarith) u).2.2.2.2.2 hu),
    fun B hB u => (hxi 1 B zero_le_one le_rfl (by linarith) u).2.2.1, fun B hB u => ?_,
    fun u h1 h2 => ?_, hMc, c0, hc0, hc0b, C, hC, ?_⟩
  · have := (hxi 1 B zero_le_one le_rfl (by linarith) u).2.2.2.1 1
    simp only [Int.cast_one, one_mul] at this
    exact this
  · have h1' : puncturePos l0 / 48 ≤ u := h1
    have h2' : u ≤ l0 / 2 - puncturePos l0 / 48 := h2
    have := (hstt u).2.2.2 0 (by simp; linarith) (by simp; linarith)
    simp only [Int.cast_zero, zero_add] at this
    exact this
  · show 2 * C / ss < c0
    have hc : 2 * |C| / c0 < ss := by linarith
    rw [div_lt_iff₀ hc0] at hc
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [le_abs_self C]

end MonopoleEquations.CuspDensityMaxSubsolution

namespace MonopoleEquations.SurfaceDegenerationHypotheses
open MonopoleEquations.CuspDensityMaxSubsolution

theorem endLocalizedEventually_holds [Fact EventuallyStandard] [Fact PunctureEstimatesHold] [Fact LatticeBumpSumProperties] [Fact TwoLogCosecantProfileProperties] [Fact MonopoleEquations.BubbleGluing.ProfileFunctionProperties]
    [Fact TwoArtanhHalfProperties] [Fact RegularizedMaxSecondDerivSumGeMin] [Fact TraceSecondDerivRules] [Fact PeriodicCosecantProfileProperties] [Fact CollarStretchFamilyProperties] : EndLocalizedEventually := by
  have hS : EventuallyStandard := Fact.out
  have hE := eventuallyInChoiceOrder_admissibleConstants (Fact.out : PunctureEstimatesHold) (Fact.out : LatticeBumpSumProperties) (Fact.out : TraceSecondDerivRules) (Fact.out : CollarStretchFamilyProperties)
  refine (hS.and hE).mono fun P ⟨hs, he⟩ => hasLocalEndModel_of_endRegionHypotheses ?_
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := he
  exact ⟨hs, Fact.out, Fact.out, Fact.out, Fact.out, Fact.out, Fact.out, Fact.out, Fact.out,
    h1, h2, h3, h4, h5, h6, h7⟩

instance instFactEndLocalizedEventually
    [Fact EventuallyStandard] [Fact PunctureEstimatesHold] [Fact LatticeBumpSumProperties] [Fact TwoLogCosecantProfileProperties] [Fact MonopoleEquations.BubbleGluing.ProfileFunctionProperties]
    [Fact TwoArtanhHalfProperties] [Fact RegularizedMaxSecondDerivSumGeMin] [Fact TraceSecondDerivRules] [Fact PeriodicCosecantProfileProperties] [Fact CollarStretchFamilyProperties] : Fact EndLocalizedEventually :=
  ⟨endLocalizedEventually_holds⟩

end MonopoleEquations.SurfaceDegenerationHypotheses
