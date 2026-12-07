import MonopoleEquations.AreaEstimates.NearPunctureSmoothness
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NearPunctureCoordinates
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

theorem differentiableAt_cuspDepth [Fact PunctureEstimatesHold] {P : LengthIndependentData} (hP : P.StandardHypotheses) {x : ℂ} (hx : x ∈ offPunctures P.baseModulus) :
    DifferentiableAt ℝ (fun x => ((-(P.cuspDepthOfData x) / 2 : ℝ) : ℂ)) x := by
  have hl := le_baseModulus hP
  have ho := ((Fact.out : PunctureEstimatesHold) P.baseModulus (by linarith)).isOpen_offPunctures_and_invariant.1
  have hb : DifferentiableAt ℝ P.cuspDepthOfData x :=
    (hP.cuspDepthProperties.contDiffOn_cuspDepth.contDiffAt (ho.mem_nhds hx)).differentiableAt (by simp)
  have h2 : DifferentiableAt ℝ (fun x => -(P.cuspDepthOfData x) / 2) x := by
    simp_rw [div_eq_mul_inv]; exact hb.neg.mul_const _
  exact Complex.ofRealCLM.differentiableAt.comp x h2

theorem differentiableAt_ofReal_re_comp {Lv : ℂ → ℂ} {x : ℂ} (h : DifferentiableAt ℝ Lv x) :
    DifferentiableAt ℝ (fun y => (((Lv y).re : ℝ) : ℂ)) x :=
  Complex.ofRealCLM.differentiableAt.comp x (Complex.reCLM.differentiableAt.comp x h)

theorem fderiv_cuspDepth_eq_interpolated_add {P : LengthIndependentData} {τ l : ℝ} {x : ℂ} {j : ℤ} {Ψ W E : ℂ → ℂ}
    (hW : DifferentiableAt ℝ W x) (hΨ : DifferentiableAt ℝ Ψ (W x))
    (hα : P.latticePhaseForm l x = LengthIndependentData.logDerivative E x - (j : ℂ) • fderiv ℝ W x)
    (hAE : fderiv ℝ (fun x => ((-(P.cuspDepthOfData x) / 2 : ℝ) : ℂ)) x - LengthIndependentData.logDerivative E x = fderiv ℝ (Ψ ∘ W) x) :
    DifferentiableAt ℝ ((fun Zv => ((1 - smoothStep τ : ℝ) : ℂ) * ((j : ℂ) * Zv + Ψ Zv)) ∘ W) x ∧
    fderiv ℝ (fun x => ((-(P.cuspDepthOfData x) / 2 : ℝ) : ℂ)) x =
      ((1 - smoothStep τ) • P.latticePhaseForm l x + smoothStep τ • fderiv ℝ (fun x => ((-(P.cuspDepthOfData x) / 2 : ℝ) : ℂ)) x) +
        fderiv ℝ ((fun Zv => ((1 - smoothStep τ : ℝ) : ℂ) * ((j : ℂ) * Zv + Ψ Zv)) ∘ W) x := by
  have hH : HasFDerivAt ((fun Zv => ((1 - smoothStep τ : ℝ) : ℂ) * ((j : ℂ) * Zv + Ψ Zv)) ∘ W)
      (((1 - smoothStep τ : ℝ) : ℂ) • ((j : ℂ) • fderiv ℝ W x + fderiv ℝ (Ψ ∘ W) x)) x := by
    have := ((hW.hasFDerivAt.const_mul (j : ℂ)).add (hΨ.comp x hW).hasFDerivAt).const_mul
      ((1 - smoothStep τ : ℝ) : ℂ)
    exact this
  refine ⟨hH.differentiableAt, ?_⟩
  rw [hH.fderiv, hα]
  apply ContinuousLinearMap.ext
  intro v
  have e := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hAE
  simp only [ContinuousLinearMap.sub_apply] at e
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_smul',
    Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  simp only [Complex.ofReal_sub, Complex.ofReal_one]
  linear_combination (1 - (smoothStep τ : ℂ)) * e

theorem exists_analyticAt_fiber_coordinate_of_le_two [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties] {P : LengthIndependentData} (hP : P.StandardHypotheses) {b2 t τ B : ℝ} (ht : P.InScaleRange t) (hD : P.IsOccurringParam τ B)
    {x0 : ℂ} {j k : ℤ} (hG : x0 ∈ P.densityDomain t) (h1 : ‖x0 - rectangularLatticePoint P.baseModulus j k‖ < 1)
    (hT : punctureDepthThreshold P b2 < |logNorm (twistCoordOfLog P.baseModulus (x0 - rectangularLatticePoint P.baseModulus j k))|) (hτ : τ ≤ 2) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h (P.complexCoordinate τ B x0) ∧ ∀ᶠ x in 𝓝 x0,
      DifferentiableAt ℝ (fun x => ((-(P.cuspDepthOfData x) / 2 : ℝ) : ℂ)) x ∧ DifferentiableAt ℝ (h ∘ P.complexCoordinate τ B) x ∧
      fderiv ℝ (fun x => ((-(P.cuspDepthOfData x) / 2 : ℝ) : ℂ)) x = P.phaseForm τ x + fderiv ℝ (h ∘ P.complexCoordinate τ B) x := by
  have h0 := le_baseModulus hP
  have hs1 := hP.isAdmissible.twenty_le_initialDepth
  have hTb : 100 + P.constants.initialDepth ≤ punctureDepthThreshold P b2 := by unfold punctureDepthThreshold; linarith [abs_nonneg b2]
  have hB : P.baseBound - 1 < B := by linarith [hD.1]
  have hev := eventually_mem_densityDomain_near_puncture hP ht hD hG h1 hT
  set l := P.rampedModulus τ with hldef
  have hl : P.baseModulus ≤ l := (hP.coordinateFamilySpec.contDiff_rampedModulus.2 τ).1
  have hZW : P.complexCoordinate τ B = P.twistedCoordinate l 1 := funext fun x => (hP.coordinateFamilySpec.complexCoordinate_eq_of_small_time τ B hB x).1 hτ
  have hWs : ContDiff ℝ ∞ (P.twistedCoordinate l 1) := contDiff_twistedCoordinate hP (by linarith)
  have hWd : ∀ x, DifferentiableAt ℝ (P.twistedCoordinate l 1) x := fun x => hWs.differentiable (by simp) x
  have hdeck : ∀ x, P.twistedCoordinate l 1 x = P.twistedCoordinate l 1 (x - rectangularLatticePoint P.baseModulus j k) + rectangularLatticePoint l j k := fun x => by
    have := (hP.coordinateFamilySpec.twistedCoordinate_map_add_latticePoint l 1 (by linarith) (x - rectangularLatticePoint P.baseModulus j k) j k).1
    rwa [sub_add_cancel] at this
  have hAl : ∀ x, x ∈ P.densityDomain t → ‖x - rectangularLatticePoint P.baseModulus j k‖ < 1 → punctureDepthThreshold P b2 < |logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k))| →
      P.latticePhaseForm l x = LengthIndependentData.logDerivative (P.fibreFactorHorizontalNeg j k) x - (j : ℂ) • fderiv ℝ (P.twistedCoordinate l 1) x := fun x hx hx1 hxT =>
    (hP.phaseFormProperties.latticePhaseForm_eq_logDerivative_horizontalNeg l j k (by linarith) x hx.1 (ne_punctures_and_norm_small_of_deep_cusp hP hx1 (by linarith)).2.2.2.2.1).2.2
  set w₀ := twistCoordOfLog P.baseModulus (x0 - rectangularLatticePoint P.baseModulus j k) with hv0
  have hp := ne_punctures_and_norm_small_of_deep_cusp hP h1 (by linarith)
  rw [hZW]
  by_cases hs : logNorm w₀ < 0
  · have Hl : LengthIndependentData.PunctureCoordSpec l := (Fact.out : PunctureEstimatesHold) l (by linarith)
    set f1 : ℂ → ℂ := fun Zv => twistCoordOfLog l (Zv - rectangularLatticePoint l j k) with hf1
    set p1 := P.twistedCoordinate l 1 x0 with hp1
    have hp1K : p1 - rectangularLatticePoint l j k = P.twistedCoordinate l 1 (x0 - rectangularLatticePoint P.baseModulus j k) := by rw [hp1, hdeck x0]; ring
    have hfW : twistCoordOfLog l (P.twistedCoordinate l 1 (x0 - rectangularLatticePoint P.baseModulus j k)) = P.radialTwistMap 1 w₀ := twistCoordOfLog_twistedCoordinate hP h1 (by linarith) hl 1
    have hfW0 : twistCoordOfLog l (P.twistedCoordinate l 1 (x0 - rectangularLatticePoint P.baseModulus j k)) ≠ 0 := by
      rw [hfW, LengthIndependentData.radialTwistMap]; exact mul_ne_zero hp.1 (Complex.exp_ne_zero _)
    have hWn : P.twistedCoordinate l 1 (x0 - rectangularLatticePoint P.baseModulus j k) ≠ -puncturePos l := by
      intro e; rw [e, twistCoordOfLog_neg_puncturePos Hl] at hfW0; exact hfW0 rfl
    have hana := Hl.analyticAt_twistCoordOfLog _ (by linarith [norm_twistedCoordinate_lt_one hP hl (a := 1) h1]) hWn
    have hf1a : AnalyticAt ℂ f1 p1 :=
      AnalyticAt.comp_of_eq (g := twistCoordOfLog l) (f := fun Zv => Zv - rectangularLatticePoint l j k) hana.1
        (analyticAt_id.sub analyticAt_const) hp1K
    have hf1p : f1 p1 ≠ 0 := by simp only [hf1, hp1K]; exact hfW0
    set Ψ := localLog f1 p1 with hΨ
    set c1 : ℂ := exp (((1 * punctureTwistAngle w₀ : ℝ) : ℂ) * I) with hc1
    refine ⟨fun Zv => ((1 - smoothStep τ : ℝ) : ℂ) * ((j : ℂ) * Zv + Ψ Zv), ?_, ?_⟩
    · exact analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).add
        (eventually_exp_localLog_eq_and_hasDerivAt hf1a hf1p).self_of_nhds.2.2.1)
    have evΨ := (hWs.continuous.continuousAt (x := x0)).eventually (eventually_exp_localLog_eq_and_hasDerivAt hf1a hf1p)
    have hQ := hev.and evΨ
    filter_upwards [hQ.eventually_nhds, hQ] with x hxN hx
    set Lv : ℂ → ℂ := fun y => Ψ (P.twistedCoordinate l 1 y) - Complex.log c1 with hLv
    have key : ∀ y, ((y ∈ P.densityDomain t ∧ ‖y - rectangularLatticePoint P.baseModulus j k‖ < 1 ∧ punctureDepthThreshold P b2 < |logNorm (twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus j k))| ∧
        (logNorm (twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus j k)) < 0 ↔ logNorm w₀ < 0) ∧
        (0 < (y - rectangularLatticePoint P.baseModulus j k).re ↔ 0 < (x0 - rectangularLatticePoint P.baseModulus j k).re)) ∧
        (f1 (P.twistedCoordinate l 1 y) ≠ 0 ∧ exp (Ψ (P.twistedCoordinate l 1 y)) = f1 (P.twistedCoordinate l 1 y) ∧ AnalyticAt ℂ Ψ (P.twistedCoordinate l 1 y) ∧
          HasDerivAt Ψ (deriv f1 (P.twistedCoordinate l 1 y) / f1 (P.twistedCoordinate l 1 y)) (P.twistedCoordinate l 1 y))) →
        exp (Lv y) = twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus j k) ∧ logNorm (twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus j k)) < 0 := by
      intro y hy
      obtain ⟨⟨hyG, hy1, hyT, hysg, -⟩, -, hye, -, -⟩ := hy
      have hbc : punctureTwistAngle (twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus j k)) = punctureTwistAngle w₀ := by unfold punctureTwistAngle; rw [ite_eq_ite_of_iff hysg]
      refine ⟨?_, hysg.mpr hs⟩
      rw [hLv]; simp only
      rw [Complex.exp_sub, hye, Complex.exp_log (Complex.exp_ne_zero _), hf1]; simp only
      rw [hdeck y, add_sub_cancel_right, twistCoordOfLog_twistedCoordinate hP hy1 (by linarith) hl 1, radialTwistMap_eq_mul_exp P 1 (by linarith), hbc]
      rw [mul_div_assoc, div_self (Complex.exp_ne_zero _), mul_one]
    have hxS : x ∈ offPunctures P.baseModulus := hx.1.1.1
    have hLvd : DifferentiableAt ℝ Lv x := by
      have := (hx.2.2.2.1.differentiableAt.restrictScalars ℝ).comp x (hWd x)
      exact this.sub_const _
    have κ0 : (-exp (((π / 4 : ℝ) : ℂ) * I)) ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)
    have hE : P.fibreFactorHorizontalNeg j k =ᶠ[𝓝 x] fun y =>
        -exp (((π / 4 : ℝ) : ℂ) * I) * exp ((((Lv y).re : ℝ) : ℂ) - Lv y) := by
      filter_upwards [hxN] with y hy
      obtain ⟨he, hneg⟩ := key y hy
      have hyT := hy.1.2.2.1
      have hv0' : twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus j k) ≠ 0 := by rw [← he]; exact Complex.exp_ne_zero _
      rw [fibreFactorHorizontalNeg_eq_of_logNorm_le P (by linarith) j k y hv0' (by rw [abs_of_neg hneg] at hyT; linarith)]
      have hre := re_eq_logNorm_of_exp_eq he
      have hn : ‖twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus j k)‖ = Real.exp (Lv y).re := by
        rw [hre, logNorm, Real.exp_log (norm_pos_iff.mpr hv0')]
      rw [hn, ← he, Complex.ofReal_exp, sub_eq_add_neg, Complex.exp_add, Complex.exp_neg]; ring
    have hβ : (fun x => ((-(P.cuspDepthOfData x) / 2 : ℝ) : ℂ)) =ᶠ[𝓝 x] fun y => (((Lv y).re : ℝ) : ℂ) := by
      filter_upwards [hxN] with y hy
      obtain ⟨he, hneg⟩ := key y hy
      have hyT := hy.1.2.2.1
      rw [abs_of_neg hneg] at hyT
      have hbe := (cuspDepth_le_two_abs_logNorm hP hy.1.2.1).2 (by rw [abs_of_neg hneg]; linarith)
      rw [hbe, abs_of_neg hneg, re_eq_logNorm_of_exp_eq he]; congr 1; ring
    have hdl : LengthIndependentData.logDerivative (P.fibreFactorHorizontalNeg j k) x = fderiv ℝ (fun y => (((Lv y).re : ℝ) : ℂ) - Lv y) x :=
      logDerivative_eq_fderiv_of_eq_const_mul_exp κ0 hE ((differentiableAt_ofReal_re_comp hLvd).sub hLvd)
    have hAE : fderiv ℝ (fun x => ((-(P.cuspDepthOfData x) / 2 : ℝ) : ℂ)) x - LengthIndependentData.logDerivative (P.fibreFactorHorizontalNeg j k) x =
        fderiv ℝ (Ψ ∘ P.twistedCoordinate l 1) x := by
      have hsub : HasFDerivAt (fun y => (((Lv y).re : ℝ) : ℂ) - Lv y)
          (fderiv ℝ (fun y => (((Lv y).re : ℝ) : ℂ)) x - fderiv ℝ Lv x) x :=
        (differentiableAt_ofReal_re_comp hLvd).hasFDerivAt.sub hLvd.hasFDerivAt
      rw [hβ.fderiv_eq, hdl, hsub.fderiv, sub_sub_cancel, hLv,
        fderiv_sub_const]; rfl
    obtain ⟨hd1, hd2⟩ := fderiv_cuspDepth_eq_interpolated_add (P := P) (τ := τ) (l := l) (j := j) (hWd x)
      (hx.2.2.2.1.differentiableAt.restrictScalars ℝ) (hAl x hx.1.1 hx.1.2.1 hx.1.2.2.1) hAE
    exact ⟨differentiableAt_cuspDepth hP hxS, hd1, by rw [LengthIndependentData.phaseForm]; exact hd2⟩
  · set Ψ : ℂ → ℂ := fun _ => 0 with hΨ
    refine ⟨fun Zv => ((1 - smoothStep τ : ℝ) : ℂ) * ((j : ℂ) * Zv + Ψ Zv),
      analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).add analyticAt_const), ?_⟩
    filter_upwards [hev.eventually_nhds, hev] with x hxN hx
    have hxS : x ∈ offPunctures P.baseModulus := hx.1.1
    have κ0 : exp (((-(π / 4) : ℝ) : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
    have hE : P.fibreFactorHorizontalNeg j k =ᶠ[𝓝 x] fun y =>
        exp (((-(π / 4) : ℝ) : ℂ) * I) * exp (((-(P.cuspDepthOfData y) / 2 : ℝ) : ℂ)) := by
      filter_upwards [hxN] with y hy
      obtain ⟨hyG, hy1, hyT, hysg, -⟩ := hy
      have hpos : 0 ≤ logNorm (twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus j k)) := not_lt.mp (mt hysg.mp hs)
      have hv0' := (ne_punctures_and_norm_small_of_deep_cusp hP hy1 (by linarith)).1
      have hbe := (cuspDepth_le_two_abs_logNorm hP hy1).2 (by linarith)
      rw [abs_of_nonneg hpos] at hyT hbe
      rw [fibreFactorHorizontalNeg_eq_of_le_logNorm P j k y hv0' (by linarith) (by linarith), hbe, Complex.ofReal_exp]
      have e : (-(2 * logNorm (twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus j k))) / 2 : ℝ) = -logNorm (twistCoordOfLog P.baseModulus (y - rectangularLatticePoint P.baseModulus j k)) := by ring
      rw [e]
    have hdl : LengthIndependentData.logDerivative (P.fibreFactorHorizontalNeg j k) x = fderiv ℝ (fun x => ((-(P.cuspDepthOfData x) / 2 : ℝ) : ℂ)) x :=
      logDerivative_eq_fderiv_of_eq_const_mul_exp κ0 hE (differentiableAt_cuspDepth hP hxS)
    have hAE : fderiv ℝ (fun x => ((-(P.cuspDepthOfData x) / 2 : ℝ) : ℂ)) x - LengthIndependentData.logDerivative (P.fibreFactorHorizontalNeg j k) x =
        fderiv ℝ (Ψ ∘ P.twistedCoordinate l 1) x := by
      have e : Ψ ∘ P.twistedCoordinate l 1 = fun _ => (0 : ℂ) := rfl
      rw [hdl, sub_self, e]; simp
    obtain ⟨hd1, hd2⟩ := fderiv_cuspDepth_eq_interpolated_add (P := P) (τ := τ) (l := l) (j := j) (hWd x)
      (differentiableAt_const _) (hAl x hx.1 hx.2.1 hx.2.2.1) hAE
    exact ⟨differentiableAt_cuspDepth hP hxS, hd1, by rw [LengthIndependentData.phaseForm]; exact hd2⟩

theorem exists_analyticAt_fiber_coordinate [Fact PunctureEstimatesHold] [Fact TwoArtanhHalfProperties] {P : LengthIndependentData} (hP : P.StandardHypotheses) {b2 t τ B : ℝ} (ht : P.InScaleRange t) (hD : P.IsOccurringParam τ B)
    {x0 : ℂ} {j k : ℤ} (hG : x0 ∈ P.densityDomain t) (h1 : ‖x0 - rectangularLatticePoint P.baseModulus j k‖ < 1)
    (hT : punctureDepthThreshold P b2 < |logNorm (twistCoordOfLog P.baseModulus (x0 - rectangularLatticePoint P.baseModulus j k))|) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h (P.complexCoordinate τ B x0) ∧ ∀ᶠ x in 𝓝 x0,
      DifferentiableAt ℝ (fun x => ((-(P.cuspDepthOfData x) / 2 : ℝ) : ℂ)) x ∧ DifferentiableAt ℝ (h ∘ P.complexCoordinate τ B) x ∧
      fderiv ℝ (fun x => ((-(P.cuspDepthOfData x) / 2 : ℝ) : ℂ)) x = P.phaseForm τ x + fderiv ℝ (h ∘ P.complexCoordinate τ B) x := by
  have h0 := le_baseModulus hP
  have hTb : 100 ≤ punctureDepthThreshold P b2 := by unfold punctureDepthThreshold; linarith [abs_nonneg b2, hP.isAdmissible.twenty_le_initialDepth]
  have hB : P.baseBound - 1 < B := by linarith [hD.1]
  have hev := eventually_mem_densityDomain_near_puncture hP ht hD hG h1 hT
  by_cases hτ : 2 < τ
  · refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [hev] with x hx
    have hs : smoothStep τ = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hc : ((fun _ : ℂ => (0 : ℂ)) ∘ P.complexCoordinate τ B) = fun _ => 0 := rfl
    refine ⟨differentiableAt_cuspDepth hP hx.1.1, by rw [hc]; exact differentiableAt_const _, ?_⟩
    rw [hc, LengthIndependentData.phaseForm, hs]
    simp
  · exact exists_analyticAt_fiber_coordinate_of_le_two hP ht hD hG h1 hT (not_lt.mp hτ)

end MonopoleEquations.NearPunctureCoordinates
