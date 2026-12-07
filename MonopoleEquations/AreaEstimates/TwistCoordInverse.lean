import MonopoleEquations.CuspNeckDensities.UntwistedLogCoordinate
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing
noncomputable section
namespace MonopoleEquations.TwistCoordInverse
open MonopoleEquations.ThickPuncturedDiscCharts

theorem le_baseModulus {P : LengthIndependentData} (hP : P.StandardHypotheses) : 2300 ≤ P.baseModulus := by
  have h := hP.isAdmissible; linarith [h.hundred_mul_terminalDepth_add_lengthOffset_le, h.twenty_le_initialDepth, h.one_le_lengthOffset, h.initialDepth_add_two_le_terminalDepth]

theorem logNorm_radialTwistMap (P : LengthIndependentData) (a : ℝ) (v : ℂ) : logNorm (P.radialTwistMap a v) = logNorm v := by
  simp only [LengthIndependentData.radialTwistMap, logNorm, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem radialTwistMap_one_radialTwistMap_neg_one (P : LengthIndependentData) (v : ℂ) : P.radialTwistMap 1 (P.radialTwistMap (-1) v) = v := by
  have h : P.radialTwistMap 1 (P.radialTwistMap (-1) v) =
      P.radialTwistMap (-1) v * exp (((1 : ℝ) * P.twists.radialTwist (logNorm (P.radialTwistMap (-1) v)) : ℝ) * I) := rfl
  rw [h, logNorm_radialTwistMap]
  unfold LengthIndependentData.radialTwistMap
  rw [mul_assoc, ← Complex.exp_add]
  have h2 : (((-1 : ℝ) * P.twists.radialTwist (logNorm v) : ℝ) : ℂ) * I + (((1 : ℝ) * P.twists.radialTwist (logNorm v) : ℝ) : ℂ) * I = 0 := by
    push_cast; ring
  rw [h2, Complex.exp_zero, mul_one]

theorem latticePoint_zero_zero (L : ℝ) : rectangularLatticePoint L 0 0 = 0 := by simp [rectangularLatticePoint]

theorem ne_zero_of_mem_openCentreNhd {P : LengthIndependentData} {b : ℝ} {y : ℂ} (hy : y ∈ openCentreNhd P b) : y ≠ 0 := by
  intro h
  have := hy.1
  rw [h, norm_zero] at this
  linarith [Real.exp_pos (-(logRadiusBound P b + 1))]

theorem neg_lt_logNorm_localCoordAtOne {P : LengthIndependentData} {b : ℝ} (hs : P.StandardHypotheses) {l : ℝ} (hl : P.baseModulus ≤ l) {y : ℂ} (hy : y ∈ openCentreNhd P b) :
    -(6 / 5 * l) < logNorm (localCoordAtOne y) := by
  have h0 := le_baseModulus hs
  have hok := hs.isAdmissible
  have ha4 : P.thickRadius + 1 < 6 / 5 * l := by
    unfold LengthIndependentData.thickRadius; linarith [hok.hundred_mul_terminalDepth_add_lengthOffset_le, hok.twenty_le_initialDepth, hok.one_le_lengthOffset, hok.initialDepth_add_two_le_terminalDepth]
  have h3 := hy.2.2
  by_cases h1 : y + 1 = 0
  · have : localCoordAtOne y = 0 := by unfold localCoordAtOne; rw [h1, div_zero]
    rw [this]; simp only [logNorm, norm_zero, Real.log_zero]; linarith
  · have hp : 0 < ‖y + 1‖ := norm_pos_iff.2 h1
    have hn : ‖localCoordAtOne y‖ = 2 * ‖y - 1‖ / ‖y + 1‖ := by
      unfold localCoordAtOne; rw [norm_div, norm_mul]; norm_num
    have hlt : Real.exp (-(P.thickRadius + 1)) < ‖localCoordAtOne y‖ := by
      rw [hn, lt_div_iff₀ hp]; exact h3
    have := Real.log_lt_log (Real.exp_pos _) hlt
    rw [Real.log_exp] at this
    unfold logNorm; linarith

theorem isOpen_puncturedDisc (l : ℝ) : IsOpen (puncturedDisc l) :=
  (isOpen_lt continuous_norm continuous_const).inter (isOpen_ne_fun continuous_id continuous_const)

theorem twistedCoordinate_untwistedLogCoord_mem_puncturedDisc {P : LengthIndependentData} {b : ℝ} (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) {l : ℝ} (hl : P.baseModulus ≤ l)
    {y : ℂ} (hy : y ∈ openCentreNhd P b) :
    P.twistedCoordinate l 1 (untwistedLogCoord P y) ∈ puncturedDisc l ∧ twistCoordOfLog l (P.twistedCoordinate l 1 (untwistedLogCoord P y)) = y ∧ P.twistedCoordinate l 1 (untwistedLogCoord P y) ∈ offPunctures l ∧
      ‖P.twistedCoordinate l 1 (untwistedLogCoord P y)‖ < 1 := by
  have h0 := le_baseModulus hs
  obtain ⟨hn, hS, hv, -, -, hX⟩ := MonopoleEquations.ThickPuncturedDiscCharts.untwistedLogCoord_spec P b hs hpun hath y hy
  have hx1 : ‖untwistedLogCoord P y‖ < 1 := by linarith
  have hW1 : ‖P.twistedCoordinate l 1 (untwistedLogCoord P y)‖ < 1 := by
    have := (hs.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint l 1 (by linarith) (untwistedLogCoord P y) 0 0).2.2.2.2.2.2
    rw [latticePoint_zero_zero, latticePoint_zero_zero, sub_zero, sub_zero] at this
    exact this.1 hx1
  have hSf : P.twistedCoordinate l 1 (untwistedLogCoord P y) ∈ offPunctures l :=
    ((hs.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint l 1 (by linarith) (untwistedLogCoord P y) 0 0).2.2.2.2.2.1).2 hS
  have hv' : twistCoordOfLog l (P.twistedCoordinate l 1 (untwistedLogCoord P y)) = y := by
    rw [(hs.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate l 1 (by linarith) (untwistedLogCoord P y)).1 hx1,
      hs.modulusChangeSpec.twistCoordOfLog_map_of_deep P.baseModulus l (by linarith) (by linarith) (untwistedLogCoord P y) hx1 (by rw [min_eq_left hl]; exact hX), hv,
      radialTwistMap_one_radialTwistMap_neg_one]
  have hne : P.twistedCoordinate l 1 (untwistedLogCoord P y) ≠ -puncturePos l := by
    intro h
    have hp := (hpun l (by linarith)).localCoordAtOne_exp_puncturePos.2
    rw [h] at hv'
    unfold twistCoordOfLog at hv'
    rw [hp] at hv'
    have hr : Real.exp (2 * l) * (-(Real.exp (-(2 * l)) / 2)) = -1 / 2 := by
      have : Real.exp (2 * l) * Real.exp (-(2 * l)) = 1 := by rw [← Real.exp_add]; simp
      linarith
    have hc : (↑(Real.exp (2 * l)) : ℂ) * -↑(Real.exp (-(2 * l)) / 2) = ((-1 / 2 : ℝ) : ℂ) := by
      rw [← hr]; push_cast; ring
    rw [hc] at hv'
    apply ne_zero_of_mem_openCentreNhd hy
    rw [← hv']
    unfold twistCoordinate
    push_cast
    norm_num
  exact ⟨⟨by linarith, hne⟩, hv', hSf, hW1⟩

theorem twistCoordInv_eq_twistedCoordinate {P : LengthIndependentData} {b : ℝ} (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) {l : ℝ} (hl : P.baseModulus ≤ l)
    {y : ℂ} (hy : y ∈ openCentreNhd P b) : twistCoordInv l y = P.twistedCoordinate l 1 (untwistedLogCoord P y) := by
  have h0 := le_baseModulus hs
  obtain ⟨hD, hv, -, -⟩ := twistedCoordinate_untwistedLogCoord_mem_puncturedDisc hs hpun hath hl hy
  have hex : y ∈ twistCoordOfLog l '' puncturedDisc l := ⟨_, hD, hv⟩
  unfold twistCoordInv
  apply (hpun l (by linarith)).twistCoordOfLog_injOn (Function.invFunOn_mem hex) hD
  exact (Function.invFunOn_eq hex).trans hv.symm

end MonopoleEquations.TwistCoordInverse

namespace MonopoleEquations.ConjugateBasePotentialPositivity
open MonopoleEquations.ThickPuncturedDiscCharts MonopoleEquations.TwistCoordInverse

theorem twistCoordInv_analyticAt_and_initialDensity_eq (P : LengthIndependentData) (b : ℝ) (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) : ∀ l, P.baseModulus ≤ l → ∀ y ∈ openCentreNhd P b,
    P.twistedCoordinate l 1 (untwistedLogCoord P y) = twistCoordInv l y ∧ AnalyticAt ℂ (twistCoordInv l) y ∧ deriv (twistCoordInv l) y = (deriv (twistCoordOfLog l) (twistCoordInv l y))⁻¹ ∧
    deriv (twistCoordOfLog l) (twistCoordInv l y) ≠ 0 ∧
    ∀ t, initialDensity P.constants l t (twistCoordInv l y) = basePotentialNeck P.constants t (scaleOfModulus P.constants l) (conj y) + 2 * logNorm (deriv (twistCoordOfLog l) (twistCoordInv l y)) := by
  intro l hl y hy
  have h0 := le_baseModulus hs
  obtain ⟨hD, hv, hSf, hW1⟩ := twistedCoordinate_untwistedLogCoord_mem_puncturedDisc hs hpun hath hl hy
  have hVi := twistCoordInv_eq_twistedCoordinate hs hpun hath hl hy
  have hA := (hpun l (by linarith))
  have hI := analyticAt_invFunOn_and_deriv_of_injOn (f := twistCoordOfLog l) (D := puncturedDisc l) (isOpen_puncturedDisc l) hA.twistCoordOfLog_injOn
    (fun w hw => ⟨(hA.analyticAt_twistCoordOfLog w hw.1 hw.2).1, (hA.analyticAt_twistCoordOfLog w hw.1 hw.2).2.1⟩) _ hD
  rw [hv] at hI
  obtain ⟨han, hder, -⟩ := hI
  have hdne : deriv (twistCoordOfLog l) (P.twistedCoordinate l 1 (untwistedLogCoord P y)) ≠ 0 := (hA.analyticAt_twistCoordOfLog _ hD.1 hD.2).2.1
  refine ⟨hVi.symm, han, ?_, ?_, ?_⟩
  · rw [hVi]; exact hder
  · rw [hVi]; exact hdne
  · intro t
    have h65 : -(6 / 5 * l) < logNorm (localCoordAtOne (twistCoordOfLog l (P.twistedCoordinate l 1 (untwistedLogCoord P y)))) := by
      rw [hv]; exact neg_lt_logNorm_localCoordAtOne hs hl hy
    have h32 : -(3 / 2 * l) < logNorm (localCoordAtOne (twistCoordOfLog l (P.twistedCoordinate l 1 (untwistedLogCoord P y)))) := by linarith
    rw [hVi, hs.initialDensityProperties.initialDensity_eq_basePotentialNeck_of_near_zero l t (by linarith) _ hSf hW1 h32 (hs.initialDensityProperties.lt_neg_logNorm_or_eq_zero_of_near_zero l (by linarith) _ hSf hW1 h65), hv]

theorem latticePhaseForm_eq_logDerivative (P : LengthIndependentData) (b : ℝ) (hs : P.StandardHypotheses) (hpun : PunctureEstimatesHold) (hath : TwoArtanhHalfProperties) : ∀ l, P.baseModulus ≤ l → ∀ y ∈ openCentreNhd P b,
    IsSmoothNear (P.fibreFactorHorizontalNeg 0 0) (untwistedLogCoord P y) ∧ P.fibreFactorHorizontalNeg 0 0 (untwistedLogCoord P y) ≠ 0 ∧ P.latticePhaseForm l (untwistedLogCoord P y) = LengthIndependentData.logDerivative (P.fibreFactorHorizontalNeg 0 0) (untwistedLogCoord P y) := by
  intro l hl y hy
  have h0 := le_baseModulus hs
  obtain ⟨hn, hS, -⟩ := MonopoleEquations.ThickPuncturedDiscCharts.untwistedLogCoord_spec P b hs hpun hath y hy
  obtain ⟨h1, h2, h3⟩ := hs.phaseFormProperties.latticePhaseForm_eq_logDerivative_horizontalNeg l 0 0 (by linarith) (untwistedLogCoord P y) hS (by rw [latticePoint_zero_zero, sub_zero]; linarith)
  refine ⟨h1, h2, ?_⟩
  rw [h3]; simp

end MonopoleEquations.ConjugateBasePotentialPositivity
