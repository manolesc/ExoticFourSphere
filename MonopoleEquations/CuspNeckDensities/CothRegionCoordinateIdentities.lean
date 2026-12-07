import MonopoleEquations.CuspNeckDensities.CothBoundRegion
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.ThickCothRegionCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable {P : LengthIndependentData}

theorem constants_bounds_of_standardHypotheses (hS : P.StandardHypotheses) : 20 ≤ P.constants.initialDepth ∧ 1 ≤ P.constants.lengthOffset ∧ 22 ≤ P.constants.terminalDepth ∧ 100 * (P.constants.terminalDepth + P.constants.lengthOffset) ≤ P.baseModulus ∧
    P.thickRadius = P.constants.terminalDepth + 10 ∧ 0 ≤ P.thickRadius ∧ 40 * (P.thickRadius + 1) ≤ P.baseModulus ∧ 2300 ≤ P.baseModulus := by
  have h := hS.isAdmissible
  have h1 := h.twenty_le_initialDepth; have h2 := h.one_le_lengthOffset; have h3 := h.initialDepth_add_two_le_terminalDepth; have h4 := h.hundred_mul_terminalDepth_add_lengthOffset_le
  refine ⟨h1, h2, by linarith, h4, rfl, ?_, ?_, ?_⟩ <;> (try unfold LengthIndependentData.thickRadius) <;> linarith

theorem mem_offPunctures_of_mem_openCothBoundRegion [Fact PunctureEstimatesHold] (hS : P.StandardHypotheses) {x : ℂ} (hx : x ∈ openCothBoundRegion P.thickRadius) {l : ℝ} (hl : P.baseModulus ≤ l) : x ∈ offPunctures l := by
  obtain ⟨-, -, -, -, -, n6, n7, n8⟩ := constants_bounds_of_standardHypotheses hS
  have hp := (Fact.out : PunctureEstimatesHold) l (by linarith)
  obtain ⟨-, -, r3⟩ := latticeReduce_eq_of_mem hx (l := l) (by linarith) n6
  have key : ∀ s : ℂ, latticeReduce l x = s → ‖localCoordAtOne (exp s)‖ = Real.exp (-(2 * l)) / 2 → False := by
    intro s hs hn
    rw [← hs, r3] at hn
    have h1 : exp x ≠ -1 := by
      intro e; rw [e] at hn; simp [localCoordAtOne] at hn
      linarith [Real.exp_pos (-(2 * l))]
    have h2 := exp_neg_lt_norm_localCoordAtOne_of_mem hx h1
    have h3 : Real.exp (-(2 * l)) ≤ Real.exp (-(P.thickRadius + 1)) := Real.exp_le_exp.2 (by linarith)
    linarith [Real.exp_pos (-(2 * l))]
  have hpos : (0 : ℝ) ≤ Real.exp (-(2 * l)) / 2 := by positivity
  constructor
  · intro e
    refine key _ e ?_
    rw [hp.localCoordAtOne_exp_puncturePos.1, Complex.norm_real, Real.norm_of_nonneg hpos]
  · intro e
    refine key _ e ?_
    rw [hp.localCoordAtOne_exp_puncturePos.2, norm_neg, Complex.norm_real, Real.norm_of_nonneg hpos]

theorem not_onBubbleSide_of_mem_openCothBoundRegion (hS : P.StandardHypotheses) {x : ℂ} (hx : x ∈ openCothBoundRegion P.thickRadius) {l : ℝ} (hl : P.baseModulus ≤ l) : ¬ OnBubbleSide l x := by
  obtain ⟨-, -, -, -, -, n6, n7, n8⟩ := constants_bounds_of_standardHypotheses hS
  obtain ⟨-, -, r3⟩ := latticeReduce_eq_of_mem hx (l := l) (by linarith) n6
  rintro ⟨b1, b2⟩
  have h1 : exp x ≠ -1 := by rw [← r3]; exact exp_ne_neg_one_of_norm_lt_one (by linarith)
  have h2 := exp_neg_lt_norm_localCoordAtOne_of_mem hx h1
  rw [r3] at b2
  have h3 : Real.exp (-l) ≤ Real.exp (-(P.thickRadius + 1)) := Real.exp_le_exp.2 (by linarith)
  linarith

theorem modulusChange_eq_self_of_mem_openCothBoundRegion [Fact TwoArtanhHalfProperties] (hS : P.StandardHypotheses) {x : ℂ} (hx : x ∈ openCothBoundRegion P.thickRadius) {l : ℝ} (hl : P.baseModulus ≤ l) : P.modulusChange P.baseModulus l x = x := by
  obtain ⟨-, -, -, -, -, n6, n7, n8⟩ := constants_bounds_of_standardHypotheses hS
  obtain ⟨r1, r2, r3⟩ := latticeReduce_eq_of_mem hx (l := P.baseModulus) (by linarith) n6
  have r2' : rectangularLatticePoint l 0 (imagLatticeIndex x) = imagLatticeIndex x * (2 * π * I) := by simp [rectangularLatticePoint]
  have ha := ((Fact.out : TwoArtanhHalfProperties).abs_re_le_abs_im_le_reduce P.baseModulus (by linarith) x)
  have hre : (latticeReduce P.baseModulus x).re = x.re := by rw [r1, r2]; simp
  have hmin : min P.baseModulus l = P.baseModulus := min_eq_left hl
  have hf := hS.modulusChangeSpec.eq_self_of_shallow P.baseModulus l (by linarith) (by linarith) (latticeReduce P.baseModulus x)
    (by rw [hre, hmin]; linarith [hx.1]) ha.2.1 (by
      intro hn
      have h1 : exp x ≠ -1 := by rw [← r3]; exact exp_ne_neg_one_of_norm_lt_one hn
      have h2 := exp_neg_lt_norm_localCoordAtOne_of_mem hx h1
      rw [r3, hmin]
      have h3 : Real.exp (-(P.baseModulus / 2)) ≤ Real.exp (-(P.thickRadius + 1)) := Real.exp_le_exp.2 (by linarith)
      linarith)
  have hd := hS.modulusChangeSpec.map_add_latticePoint P.baseModulus l (by linarith) (by linarith) (latticeReduce P.baseModulus x) 0 (imagLatticeIndex x)
  have e : latticeReduce P.baseModulus x + rectangularLatticePoint P.baseModulus 0 (imagLatticeIndex x) = x := by rw [r1]; ring
  rw [e, hf, r2', ← r2, e] at hd
  exact hd

theorem abs_logNorm_twistCoordinate_le_one {η : ℂ} (h : 2 ≤ ‖η‖) : |logNorm (twistCoordinate η)| ≤ 1 := by
  unfold twistCoordinate logNorm
  have h1 : 2 * ‖η‖ - 1 ≤ ‖2 * η - 1‖ := by
    have := norm_sub_norm_le (2 * η) 1; rw [norm_mul] at this; norm_num at this; linarith
  have h2 : ‖2 * η - 1‖ ≤ 2 * ‖η‖ + 1 := by
    have := norm_sub_le (2 * η) 1; rw [norm_mul] at this; norm_num at this; linarith
  have h3 : 2 * ‖η‖ - 1 ≤ ‖2 * η + 1‖ := by
    have := norm_sub_norm_le (2 * η) (-1); rw [norm_mul] at this; norm_num at this; linarith
  have h4 : ‖2 * η + 1‖ ≤ 2 * ‖η‖ + 1 := by
    have := norm_add_le (2 * η) 1; rw [norm_mul] at this; norm_num at this; linarith
  rw [norm_div]
  have p1 : 0 < ‖2 * η - 1‖ := by linarith
  have p2 : 0 < ‖2 * η + 1‖ := by linarith
  rw [Real.log_div p1.ne' p2.ne', abs_le]
  have q1 : Real.log (‖2 * η - 1‖ / ‖2 * η + 1‖) ≤ ‖2 * η - 1‖ / ‖2 * η + 1‖ - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have q2 : Real.log (‖2 * η + 1‖ / ‖2 * η - 1‖) ≤ ‖2 * η + 1‖ / ‖2 * η - 1‖ - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div p1.ne' p2.ne'] at q1
  rw [Real.log_div p2.ne' p1.ne'] at q2
  have q3 : ‖2 * η - 1‖ / ‖2 * η + 1‖ ≤ 2 := by rw [div_le_iff₀ p2]; linarith
  have q4 : ‖2 * η + 1‖ / ‖2 * η - 1‖ ≤ 2 := by rw [div_le_iff₀ p1]; linarith
  constructor <;> linarith

theorem twistedCoordinate_eq_self_of_mem_openCothBoundRegion [Fact TwoArtanhHalfProperties] (hS : P.StandardHypotheses) {x : ℂ} (hx : x ∈ openCothBoundRegion P.thickRadius) {l : ℝ} (hl : P.baseModulus ≤ l) (a : ℝ) :
    P.twistedCoordinate l a x = x := by
  obtain ⟨-, -, -, -, -, n6, n7, n8⟩ := constants_bounds_of_standardHypotheses hS
  obtain ⟨-, -, r3⟩ := latticeReduce_eq_of_mem hx (l := l) (by linarith) n6
  have h := (hS.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate l a (by linarith) x).2.1
  rw [modulusChange_eq_self_of_mem_openCothBoundRegion hS hx hl] at h
  apply h
  intro hn
  have h1 : exp x ≠ -1 := by rw [← r3]; exact exp_ne_neg_one_of_norm_lt_one hn
  have h2 := exp_neg_lt_norm_localCoordAtOne_of_mem hx h1
  unfold twistCoordOfLog
  rw [r3]
  apply abs_logNorm_twistCoordinate_le_one
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h3 : Real.exp (2 * l) * Real.exp (-(P.thickRadius + 1)) ≤ Real.exp (2 * l) * ‖localCoordAtOne (exp x)‖ := by gcongr
  rw [← Real.exp_add] at h3
  have h4 := Real.add_one_le_exp (2 * l + -(P.thickRadius + 1))
  linarith

theorem cuspDepth_eq_zero_of_mem_openCothBoundRegion [Fact PunctureEstimatesHold] (hS : P.StandardHypotheses) {x : ℂ} (hx : x ∈ openCothBoundRegion P.thickRadius) : P.cuspDepthOfData x = 0 := by
  by_contra h
  exact not_onBubbleSide_of_mem_openCothBoundRegion hS hx le_rfl (hS.cuspDepthProperties.norm_latticeReduce_le_of_cuspDepth_ne_zero x (mem_offPunctures_of_mem_openCothBoundRegion hS hx le_rfl) h).2.1

theorem complexCoordinate_eq_self_of_mem_openCothBoundRegion [Fact TwoArtanhHalfProperties] (hS : P.StandardHypotheses) {x : ℂ} (hx : x ∈ openCothBoundRegion P.thickRadius) {τ : ℝ} (hτ : τ ≤ -2) : P.complexCoordinate τ P.baseBound x = x := by
  rw [(hS.coordinateFamilySpec.complexCoordinate_eq_of_small_time τ P.baseBound (by linarith) x).1 (by linarith)]
  exact twistedCoordinate_eq_self_of_mem_openCothBoundRegion hS hx (hS.coordinateFamilySpec.contDiff_rampedModulus.2 τ).1 1

theorem initialDensity_eq_of_mem_openCothBoundRegion (hS : P.StandardHypotheses) {x : ℂ} (hx : x ∈ openCothBoundRegion P.thickRadius) {l : ℝ} (hl : P.baseModulus ≤ l) (t : ℝ) :
    initialDensity P.constants l t x = P.constants.basePotential (scaleOfModulus P.constants l) .horizontalDeck (exp x) + 2 * x.re := by
  obtain ⟨-, -, -, -, -, n6, n7, n8⟩ := constants_bounds_of_standardHypotheses hS
  exact hS.initialDensityProperties.initialDensity_eq_basePotential_add_two_mul_re l t (by linarith) x (by linarith [hx.1]) (exp_ne_one_of_mem_openCothBoundRegion hx) (by linarith [neg_lt_logNorm_localCoordAtOne_of_mem n6 hx])

theorem density_eq_of_mem_openCothBoundRegion [Fact TwoArtanhHalfProperties] (hS : P.StandardHypotheses) {x : ℂ} (hx : x ∈ openCothBoundRegion P.thickRadius) {τ : ℝ} (hτ : τ ≤ -2) (t : ℝ) :
    P.density t τ P.baseBound x = P.constants.basePotential (scaleOfModulus P.constants (P.rampedModulus τ)) .horizontalDeck (exp x) + 2 * x.re := by
  unfold LengthIndependentData.density
  have h0 : smoothStep (τ - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [h0, twistedCoordinate_eq_self_of_mem_openCothBoundRegion hS hx (hS.coordinateFamilySpec.contDiff_rampedModulus.2 τ).1 1, initialDensity_eq_of_mem_openCothBoundRegion hS hx (hS.coordinateFamilySpec.contDiff_rampedModulus.2 τ).1]
  ring

theorem fibreFactorHorizontalDeck_eq_of_mem_openCothBoundRegion [Fact TwoArtanhHalfProperties] (hS : P.StandardHypotheses) {x : ℂ} (hx : x ∈ openCothBoundRegion P.thickRadius) {l : ℝ} (hl : P.baseModulus ≤ l) :
    P.fibreFactorHorizontalDeck l 0 x = P.fibreFactorHorizontalDeck P.baseModulus 0 x := by
  unfold LengthIndependentData.fibreFactorHorizontalDeck
  rw [twistedCoordinate_eq_self_of_mem_openCothBoundRegion hS hx hl 1, twistedCoordinate_eq_self_of_mem_openCothBoundRegion hS hx le_rfl 1]
  simp

theorem phaseForm_eq_logDerivative_of_mem_openCothBoundRegion [Fact TwoArtanhHalfProperties] (hS : P.StandardHypotheses) {x : ℂ} (hx : x ∈ openCothBoundRegion P.thickRadius) {τ : ℝ} (hτ : τ ≤ -2) :
    IsSmoothNear (P.fibreFactorHorizontalDeck P.baseModulus 0) x ∧ P.fibreFactorHorizontalDeck P.baseModulus 0 x ≠ 0 ∧ P.phaseForm τ x = LengthIndependentData.logDerivative (P.fibreFactorHorizontalDeck P.baseModulus 0) x := by
  obtain ⟨-, -, -, -, -, n6, n7, n8⟩ := constants_bounds_of_standardHypotheses hS
  have hl := (hS.coordinateFamilySpec.contDiff_rampedModulus.2 τ).1
  have key : ∀ l, P.baseModulus ≤ l → IsSmoothNear (P.fibreFactorHorizontalDeck l 0) x ∧ P.fibreFactorHorizontalDeck l 0 x ≠ 0 ∧ P.latticePhaseForm l x = LengthIndependentData.logDerivative (P.fibreFactorHorizontalDeck l 0) x := by
    intro l hl
    have h := hS.phaseFormProperties.latticePhaseForm_eq_logDerivative_horizontalDeck l 0 (by linarith) x (by simp; linarith [hx.1])
      (by rw [twistedCoordinate_eq_self_of_mem_openCothBoundRegion hS hx hl 1]; simpa using exp_ne_one_of_mem_openCothBoundRegion hx)
      (by rw [twistedCoordinate_eq_self_of_mem_openCothBoundRegion hS hx hl 1]; simp; linarith [neg_lt_logNorm_localCoordAtOne_of_mem n6 hx])
    refine ⟨h.1, h.2.1, ?_⟩
    rw [h.2.2]; simp
  refine ⟨(key _ le_rfl).1, (key _ le_rfl).2.1, ?_⟩
  unfold LengthIndependentData.phaseForm
  have h0 : smoothStep τ = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [h0, (key _ hl).2.2]
  have e : P.fibreFactorHorizontalDeck (P.rampedModulus τ) 0 =ᶠ[𝓝 x] P.fibreFactorHorizontalDeck P.baseModulus 0 := by
    filter_upwards [(isOpen_openCothBoundRegion P.thickRadius).mem_nhds hx] with y hy
    exact fibreFactorHorizontalDeck_eq_of_mem_openCothBoundRegion hS hy hl
  unfold LengthIndependentData.logDerivative
  rw [e.fderiv_eq, e.eq_of_nhds]
  simp

end MonopoleEquations.ThickCothRegionCharts
