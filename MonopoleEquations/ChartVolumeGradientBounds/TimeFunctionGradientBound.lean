import MonopoleEquations.ChartVolumeGradientBounds.BubbleGluingConditions
open scoped ContDiff Topology Real
open Set Metric Filter
noncomputable section
namespace MonopoleEquations.BubbleGluing

namespace TimeFunctionGradient

lemma staggeredStep_six_nonneg_and_le_one (s : ℝ) : 0 ≤ staggeredStep 6 s ∧ staggeredStep 6 s ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

lemma staggeredStep_six_eq_zero_of_le {s : ℝ} (hs : s ≤ 5 / 6) : staggeredStep 6 s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma norm_fderiv_timeFunction_comp_le (a : DeformationData) (s : ℝ) (φ' : RealFourSpace → RealFourSpace) (ξ : RealFourSpace) (C : ℝ)
    (hb : DifferentiableAt ℝ (a.initialTimeFunction ∘ φ') ξ) (ht : DifferentiableAt ℝ (a.terminalTimeFunction ∘ φ') ξ)
    (hb' : ‖fderiv ℝ (a.initialTimeFunction ∘ φ') ξ‖ ≤ C) (ht' : ‖fderiv ℝ (a.terminalTimeFunction ∘ φ') ξ‖ ≤ C) :
    ‖fderiv ℝ (a.timeFunction s ∘ φ') ξ‖ ≤ C := by
  obtain ⟨h0, h1⟩ := staggeredStep_six_nonneg_and_le_one s
  have e : a.timeFunction s ∘ φ' = fun y => (1 - staggeredStep 6 s) * (a.initialTimeFunction ∘ φ') y + staggeredStep 6 s * (a.terminalTimeFunction ∘ φ') y := rfl
  have hd : HasFDerivAt (fun y => (1 - staggeredStep 6 s) * (a.initialTimeFunction ∘ φ') y + staggeredStep 6 s * (a.terminalTimeFunction ∘ φ') y)
      ((1 - staggeredStep 6 s) • fderiv ℝ (a.initialTimeFunction ∘ φ') ξ + staggeredStep 6 s • fderiv ℝ (a.terminalTimeFunction ∘ φ') ξ) ξ :=
    ((hb.hasFDerivAt).const_mul (1 - staggeredStep 6 s)).add ((ht.hasFDerivAt).const_mul (staggeredStep 6 s))
  rw [e, hd.fderiv]
  calc _ ≤ ‖(1 - staggeredStep 6 s) • fderiv ℝ (a.initialTimeFunction ∘ φ') ξ‖ + ‖staggeredStep 6 s • fderiv ℝ (a.terminalTimeFunction ∘ φ') ξ‖ :=
        norm_add_le _ _
    _ ≤ (1 - staggeredStep 6 s) * C + staggeredStep 6 s * C := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg h0]
        have h2 : 0 ≤ 1 - staggeredStep 6 s := by linarith
        gcongr
    _ = C := by ring

end TimeFunctionGradient

theorem cutoffGradientBoundsHold_of_fact [Fact CutoffGradientBounded] [Fact InitialTimeGradientSmall] [Fact TerminalTimeGradientSmall] [Fact TimeCutoffPropertiesHold] : CutoffGradientBoundsHold := by
  have h := (Fact.out : CutoffGradientBounded).and ((Fact.out : InitialTimeGradientSmall).and_const ((Fact.out : TerminalTimeGradientSmall).and_const (Fact.out : TimeCutoffPropertiesHold)))
  refine h.mono ?_
  intro a C' C₁ _ ok hP
  obtain ⟨C₂, C₃, _, _, hC₂, _, hZ, hB, hT, hTau⟩ := hP
  intro s x hx kv φ e' φ' hq h0 hc hm hth
  have hg : IsSmoothLiftedChart a s x φ φ' := ⟨hx, ⟨kv, e', hq⟩, h0, hc, hm, hth⟩
  refine ⟨(hZ s x φ φ' hg).trans hC₂, fun ξ hξ => ?_⟩
  have hUA : IsOpen a.domainAwayFromTube := (ok.domain_estimate a.collar ok.isAdaptedExtendedCollar).1
  have hφd : DifferentiableAt ℝ φ' ξ :=
    (hc.contDiffAt (isOpen_ball.mem_nhds hξ)).differentiableAt (by simp)
  have hmem : φ' ξ ∈ a.domainAwayFromTube := hm hξ
  have hbd : DifferentiableAt ℝ (a.initialTimeFunction ∘ φ') ξ :=
    ((hTau.1.contDiffAt (hUA.mem_nhds hmem)).differentiableAt (by simp)).comp ξ hφd
  by_cases hs : s ≤ 5 / 6
  · have e : a.timeFunction s = a.initialTimeFunction := by
      funext y; simp only [DeformationData.timeFunction, TimeFunctionGradient.staggeredStep_six_eq_zero_of_le hs]; ring
    rw [e]; exact hB s x φ φ' hg ξ hξ
  · have htd : DifferentiableAt ℝ (a.terminalTimeFunction ∘ φ') ξ :=
      ((hTau.2.1.contDiffAt (hUA.mem_nhds hmem)).differentiableAt (by simp)).comp ξ hφd
    exact TimeFunctionGradient.norm_fderiv_timeFunction_comp_le a s φ' ξ _ hbd htd (hB s x φ φ' hg ξ hξ)
      (hT s x φ φ' (by linarith) hg ξ hξ)

instance instFactCutoffGradientBoundsHold
    [Fact CutoffGradientBounded] [Fact InitialTimeGradientSmall] [Fact TerminalTimeGradientSmall] [Fact TimeCutoffPropertiesHold] : Fact CutoffGradientBoundsHold := ⟨cutoffGradientBoundsHold_of_fact⟩

end MonopoleEquations.BubbleGluing
