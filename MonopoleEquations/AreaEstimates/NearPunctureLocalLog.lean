import MonopoleEquations.AreaEstimates.GluingHypotheses
open scoped ContDiff Topology Real ComplexConjugate
open Set Metric Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.NearPunctureCoordinates
open MonopoleEquations.BubbleGluing MonopoleEquations.SurfaceDegenerationHypotheses

def localLog (f : ℂ → ℂ) (p q : ℂ) : ℂ := Complex.log (f q / f p) + Complex.log (f p)

theorem re_eq_logNorm_of_exp_eq {w u : ℂ} (h : exp w = u) : w.re = logNorm u := by
  rw [← h, logNorm, Complex.norm_exp, Real.log_exp]

theorem eventually_exp_localLog_eq_and_hasDerivAt {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p) (h0 : f p ≠ 0) :
    ∀ᶠ q in 𝓝 p, f q ≠ 0 ∧ exp (localLog f p q) = f q ∧ AnalyticAt ℂ (localLog f p) q ∧
      HasDerivAt (localLog f p) (deriv f q / f q) q := by
  have hc : ContinuousAt (fun q => f q / f p) p := hf.continuousAt.div_const _
  have h1 : (fun q => f q / f p) p ∈ slitPlane := by simp [h0]
  have hs : ∀ᶠ q in 𝓝 p, f q / f p ∈ slitPlane := hc.preimage_mem_nhds (isOpen_slitPlane.mem_nhds h1)
  filter_upwards [hs, hf.eventually_analyticAt] with q hq ha
  have hq0 : f q ≠ 0 := by
    intro h; rw [h, zero_div] at hq; exact slitPlane_ne_zero hq rfl
  have had : AnalyticAt ℂ (fun q => f q / f p) q := ha.div_const
  refine ⟨hq0, ?_, ?_, ?_⟩
  · simp only [localLog, Complex.exp_add, Complex.exp_log (div_ne_zero hq0 h0), Complex.exp_log h0]
    field_simp
  · exact (had.clog hq).add analyticAt_const
  · have hd : HasDerivAt (fun q => f q / f p) (deriv f q / f p) q :=
      (ha.differentiableAt.hasDerivAt).div_const _
    have := (hd.clog hq).add_const (Complex.log (f p))
    refine this.congr_deriv ?_
    rw [div_div_div_cancel_right₀ h0]

theorem logDerivative_eq_fderiv_of_eq_const_mul_exp {E Φ : ℂ → ℂ} {κ : ℂ} {x : ℂ} (hκ : κ ≠ 0)
    (hE : E =ᶠ[𝓝 x] fun y => κ * exp (Φ y)) (hΦ : DifferentiableAt ℝ Φ x) :
    LengthIndependentData.logDerivative E x = fderiv ℝ Φ x := by
  have hd : HasFDerivAt (fun y => κ * exp (Φ y)) (κ • (exp (Φ x) • fderiv ℝ Φ x)) x :=
    (hΦ.hasFDerivAt.cexp).const_mul κ
  rw [LengthIndependentData.logDerivative, hE.fderiv_eq, hd.fderiv, hE.eq_of_nhds, smul_smul, smul_smul]
  have : (κ * exp (Φ x))⁻¹ * κ * exp (Φ x) = 1 := by
    field_simp [Complex.exp_ne_zero]
  rw [this, one_smul]

theorem smoothCutoff_eq_one_of_le {t : ℝ} (h : t ≤ 1) : smoothCutoff t = 1 := Real.smoothTransition.one_of_one_le (by linarith)
theorem smoothCutoff_eq_zero_of_two_le {t : ℝ} (h : 2 ≤ t) : smoothCutoff t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

theorem cutoffOneSub_eq_one_of_norm_le {w : ℂ} (h0 : w ≠ 0) (hw : ‖w‖ ≤ 1 / 100) : cutoffOneSubAtThreePoints w = 1 := by
  have hn : normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
  have hn' : normSq (w - 1) = ‖w - 1‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr h0
  have hw1 : 99 / 100 ≤ ‖w - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) w; rw [norm_sub_rev] at this; simp at this; linarith
  have h1 : smoothCutoff (1 / (cutoffRadius ^ 2 * normSq w)) = 0 := by
    apply smoothCutoff_eq_zero_of_two_le; rw [hn, cutoffRadius, le_div_iff₀ (by positivity)]; nlinarith
  have h2 : smoothCutoff (normSq w / cutoffRadius ^ 2) = 1 := by
    apply smoothCutoff_eq_one_of_le; rw [hn, cutoffRadius, div_le_one (by positivity)]; nlinarith
  have h3 : smoothCutoff (normSq (w - 1) / cutoffRadius ^ 2) = 0 := by
    apply smoothCutoff_eq_zero_of_two_le; rw [hn', cutoffRadius, le_div_iff₀ (by positivity)]; nlinarith
  rw [cutoffOneSubAtThreePoints, h1, h2, h3]; simp

theorem cutoffOneSub_eq_neg_of_le_norm {w : ℂ} (hw : 100 ≤ ‖w‖) : cutoffOneSubAtThreePoints w = -w := by
  have hn : normSq w = ‖w‖ ^ 2 := Complex.normSq_eq_norm_sq w
  have hn' : normSq (w - 1) = ‖w - 1‖ ^ 2 := Complex.normSq_eq_norm_sq _
  have hw1 : 99 ≤ ‖w - 1‖ := by
    have := norm_sub_norm_le w 1; simp at this; linarith
  have h1 : smoothCutoff (1 / (cutoffRadius ^ 2 * normSq w)) = 1 := by
    apply smoothCutoff_eq_one_of_le; rw [hn, cutoffRadius, div_le_one (by positivity)]; nlinarith
  have h2 : smoothCutoff (normSq w / cutoffRadius ^ 2) = 0 := by
    apply smoothCutoff_eq_zero_of_two_le; rw [hn, cutoffRadius, le_div_iff₀ (by positivity)]; nlinarith
  have h3 : smoothCutoff (normSq (w - 1) / cutoffRadius ^ 2) = 0 := by
    apply smoothCutoff_eq_zero_of_two_le; rw [hn', cutoffRadius, le_div_iff₀ (by positivity)]; nlinarith
  rw [cutoffOneSubAtThreePoints, h1, h2, h3]; simp

theorem rampedDepthCorrection_horizontalNeg (a : ℝ) (w : ℂ) : rampedDepthCorrection a .horizontalNeg w = -(2 * logNorm w * smoothStep (2 * logNorm w - a)) / 2 := by
  simp [rampedDepthCorrection, smoothRamp, endDepth, isVertical]

theorem radialTwist_eq_pi_div_two_of_le (t : TwistFunctions) {s : ℝ} (h : s ≤ -2) : t.radialTwist s = π / 2 := by
  have h1 := t.radialTwist_neg s; have h2 := t.radialTwist_eq_neg_pi_div_two (-s) (by linarith); linarith
theorem radialTwist_eq_neg_pi_div_two_of_le (t : TwistFunctions) {s : ℝ} (h : 2 ≤ s) : t.radialTwist s = -(π / 2) := t.radialTwist_eq_neg_pi_div_two s h

theorem hundred_le_exp_hundred : (100 : ℝ) ≤ Real.exp 100 := by
  have := Real.add_one_le_exp (100 : ℝ); linarith

theorem norm_le_of_logNorm_le_neg_hundred {v : ℂ} (h0 : v ≠ 0) (h : logNorm v ≤ -100) : ‖v‖ ≤ 1 / 100 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr h0
  have h1 : ‖v‖ ≤ Real.exp (-100) := (Real.log_le_iff_le_exp hp).mp h
  rw [Real.exp_neg] at h1
  have := hundred_le_exp_hundred
  calc ‖v‖ ≤ (Real.exp 100)⁻¹ := h1
    _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) this

theorem le_norm_of_hundred_le_logNorm {v : ℂ} (h0 : v ≠ 0) (h : 100 ≤ logNorm v) : 100 ≤ ‖v‖ := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr h0
  have h1 : Real.exp 100 ≤ ‖v‖ := (Real.le_log_iff_exp_le hp).mp h
  linarith [hundred_le_exp_hundred]

theorem conj_unitVector_neg_inv_conj {v : ℂ} (h0 : v ≠ 0) : conj (unitVector (-(conj v)⁻¹)) = -((‖v‖ : ℝ) : ℂ) * v⁻¹ := by
  have hp : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h0)
  simp only [unitVector, norm_neg, norm_inv, Complex.norm_conj, map_div₀, map_neg, map_inv₀,
    Complex.conj_conj, Complex.conj_ofReal, Complex.ofReal_inv]
  field_simp

theorem fibreFactorHorizontalNeg_eq_of_logNorm_le (P : LengthIndependentData) (hs1 : 0 ≤ P.constants.initialDepth) (j k : ℤ) (x : ℂ)
    (h0 : twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k) ≠ 0) (hv : logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k)) ≤ -100) :
    P.fibreFactorHorizontalNeg j k x = -exp (((π / 4 : ℝ) : ℂ) * I) * ((‖twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k)‖ : ℝ) : ℂ) *
      (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k))⁻¹ := by
  simp only [LengthIndependentData.fibreFactorHorizontalNeg]
  set v := twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k)
  have hg : rampedDepthCorrection P.constants.initialDepth .horizontalNeg v = 0 := by
    rw [rampedDepthCorrection_horizontalNeg, show smoothStep (2 * logNorm v - P.constants.initialDepth) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith)]; simp
  have hw : cutoffOneSubAtThreePoints (conj v)⁻¹ = -(conj v)⁻¹ := by
    apply cutoffOneSub_eq_neg_of_le_norm
    rw [norm_inv, Complex.norm_conj]
    have := norm_le_of_logNorm_le_neg_hundred h0 hv
    have hp : 0 < ‖v‖ := norm_pos_iff.mpr h0
    rw [le_inv_comm₀ (by norm_num) hp]; linarith
  rw [hg, hw, conj_unitVector_neg_inv_conj h0, radialTwist_eq_pi_div_two_of_le P.twists (by linarith)]
  simp only [Real.exp_zero, Complex.ofReal_one, one_mul]
  have : ((π / 2 / 2 : ℝ) : ℂ) = ((π / 4 : ℝ) : ℂ) := by congr 1; ring
  rw [this]; ring

theorem fibreFactorHorizontalNeg_eq_of_le_logNorm (P : LengthIndependentData) (j k : ℤ) (x : ℂ)
    (h0 : twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k) ≠ 0) (hv : 100 ≤ logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k)))
    (hs : P.constants.initialDepth + 2 ≤ 2 * logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k))) :
    P.fibreFactorHorizontalNeg j k x = exp (((-(π / 4) : ℝ) : ℂ) * I) *
      ((Real.exp (-logNorm (twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k))) : ℝ) : ℂ) := by
  simp only [LengthIndependentData.fibreFactorHorizontalNeg]
  set v := twistCoordOfLog P.baseModulus (x - rectangularLatticePoint P.baseModulus j k)
  have hg : rampedDepthCorrection P.constants.initialDepth .horizontalNeg v = -logNorm v := by
    rw [rampedDepthCorrection_horizontalNeg, show smoothStep (2 * logNorm v - P.constants.initialDepth) = 1 from Real.smoothTransition.one_of_one_le (by linarith)]; ring
  have hw : cutoffOneSubAtThreePoints (conj v)⁻¹ = 1 := by
    have hp : 0 < ‖v‖ := norm_pos_iff.mpr h0
    apply cutoffOneSub_eq_one_of_norm_le (by simpa using h0)
    rw [norm_inv, Complex.norm_conj]
    have := le_norm_of_hundred_le_logNorm h0 hv
    rw [inv_le_comm₀ hp (by norm_num)]; linarith
  rw [hg, hw, radialTwist_eq_neg_pi_div_two_of_le P.twists (by linarith)]
  simp [unitVector]
  have : ((-(π / 2) / 2 : ℝ) : ℂ) = ((-(π / 4) : ℝ) : ℂ) := by congr 1; ring
  push_cast at this ⊢
  rw [this]; ring

end MonopoleEquations.NearPunctureCoordinates
