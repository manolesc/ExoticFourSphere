import MonopoleEquations.AreaEstimates.CuspAreaIntegralBounds
open scoped Topology Real ENNReal ComplexConjugate
open Set Metric Filter MeasureTheory Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspAreaDecay
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

theorem exp_neg_mul_one_add_le_one (u : ℝ) : Real.exp (-u) * (1 + u) ≤ 1 := by
  rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos u), mul_one]
  linarith [Real.add_one_le_exp u]

theorem baseModulus_ge_twenty_two_hundred (P : LengthIndependentData) (hS : P.StandardHypotheses) : 2200 ≤ P.baseModulus := by
  have := hS.isAdmissible.hundred_mul_terminalDepth_add_lengthOffset_le; have := hS.isAdmissible.initialDepth_add_two_le_terminalDepth; have := hS.isAdmissible.twenty_le_initialDepth; have := hS.isAdmissible.one_le_lengthOffset; nlinarith

theorem four_mul_exp_neg_two_baseModulus_lt (P : LengthIndependentData) (hS : P.StandardHypotheses) : 4 * Real.exp (-(2 * P.baseModulus)) < 1 / 100 := by
  have h := exp_neg_mul_one_add_le_one (2 * P.baseModulus)
  have := baseModulus_ge_twenty_two_hundred P hS
  have hp := Real.exp_pos (-(2 * P.baseModulus))
  nlinarith

theorem radialTwist_eq_of_abs_sub_lt_one (P : LengthIndependentData) {s s' : ℝ} (hs : 10 < |s|) (hss : |s' - s| < 1) : P.twists.radialTwist s' = P.twists.radialTwist s := by
  have hss' := abs_lt.1 hss
  rcases le_or_gt 0 s with h | h
  · rw [abs_of_nonneg h] at hs
    rw [P.twists.radialTwist_eq_neg_pi_div_two s' (by linarith), P.twists.radialTwist_eq_neg_pi_div_two s (by linarith)]
  · rw [abs_of_neg h] at hs
    have e : ∀ u, u ≤ -2 → P.twists.radialTwist u = π / 2 := fun u hu => by
      have := P.twists.radialTwist_eq_neg_pi_div_two (-u) (by linarith); rw [P.twists.radialTwist_neg] at this; linarith
    rw [e s' (by linarith), e s (by linarith)]

theorem cusp_properties_of_terminalDepth_add_le_cuspDepth (P : LengthIndependentData) (hS : P.StandardHypotheses) (hPun : PunctureEstimatesHold) {t : ℝ} {x : ℂ} (hx : x ∈ P.densityRegion t)
    (hb : P.constants.terminalDepth + 20 ≤ P.cuspDepthOfData x) :
    latticeReduce P.baseModulus x = x ∧ ‖x‖ ≤ 3 * Real.exp (-(2 * P.baseModulus)) ∧ 10 < |logNorm (twistCoordOfLog P.baseModulus x)| ∧
      P.cuspDepthOfData x = 2 * |logNorm (twistCoordOfLog P.baseModulus x)| ∧ x ≠ (puncturePos P.baseModulus : ℂ) ∧ x ≠ -(puncturePos P.baseModulus : ℂ) ∧ x.re ≠ 0 ∧
      AnalyticAt ℂ (twistCoordOfLog P.baseModulus) x ∧ twistCoordOfLog P.baseModulus x ≠ 0 ∧ ‖x‖ < 2 := by
  have hl0 := baseModulus_ge_twenty_two_hundred P hS
  have hP := hPun P.baseModulus (by linarith)
  obtain ⟨⟨hF, hSf⟩, htA⟩ := hx
  have hred : latticeReduce P.baseModulus x = x := by
    have h1 : realLatticeIndex P.baseModulus x = 0 := hF.1
    have h2 : imagLatticeIndex x = 0 := hF.2
    simp [latticeReduce, rectangularLatticePoint, h1, h2]
  have hne : P.cuspDepthOfData x ≠ 0 := by linarith [hS.isAdmissible.initialDepth_add_two_le_terminalDepth, hS.isAdmissible.twenty_le_initialDepth]
  obtain ⟨hsz, -, hlv⟩ := hS.cuspDepthProperties.norm_latticeReduce_le_of_cuspDepth_ne_zero x hSf hne
  rw [hred] at hsz hlv
  have hsm := four_mul_exp_neg_two_baseModulus_lt P hS
  have hx1 : ‖x‖ < 1 := by linarith
  have hx2 : ‖x‖ < 2 := by linarith
  have hdeep := hS.cuspDepthProperties.cuspDepth_le_two_mul_abs_logNorm x (by rw [hred]; exact hx1)
  rw [hred] at hdeep
  have hbe : P.cuspDepthOfData x = 2 * |logNorm (twistCoordOfLog P.baseModulus x)| := hdeep.2 (Or.inr (by linarith [hS.isAdmissible.initialDepth_add_two_le_terminalDepth]))
  have h10 : 10 < |logNorm (twistCoordOfLog P.baseModulus x)| := by linarith [hS.isAdmissible.twenty_le_initialDepth]
  have hxp : x ≠ (puncturePos P.baseModulus : ℂ) := by have := hSf.1; rwa [hred] at this
  have hxm : x ≠ -(puncturePos P.baseModulus : ℂ) := by have := hSf.2; rwa [hred] at this
  have hana := hP.analyticAt_twistCoordOfLog x hx2 hxm
  have hv0 : twistCoordOfLog P.baseModulus x ≠ 0 := fun h => hxp (hana.2.2.2.1.mp h)
  refine ⟨hred, hsz, h10, hbe, hxp, hxm, ?_, hana.1, hv0, hx2⟩
  intro hre
  have hcmp := hP.abs_logNorm_sub_le_three x hx2 hxp hxm
  have hpos := hP.puncturePos_bounds
  have hp0 : 0 < puncturePos P.baseModulus := lt_of_lt_of_le (by positivity) hpos.1
  have hlogp : -(2 * P.baseModulus) - Real.log 4 ≤ Real.log (puncturePos P.baseModulus) := by
    have := Real.log_le_log (by positivity) hpos.1
    rwa [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at this
  have hlog_four : Real.log 4 ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
  have hm : puncturePos P.baseModulus ≤ ‖x - (puncturePos P.baseModulus : ℂ)‖ := by
    have := Complex.abs_re_le_norm (x - (puncturePos P.baseModulus : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re, hre, zero_sub, abs_neg, abs_of_pos hp0] at this
    exact this
  have hm' : puncturePos P.baseModulus ≤ ‖x + (puncturePos P.baseModulus : ℂ)‖ := by
    have := Complex.abs_re_le_norm (x + (puncturePos P.baseModulus : ℂ))
    simp only [Complex.add_re, Complex.ofReal_re, hre, zero_add, abs_of_pos hp0] at this
    exact this
  have l1 : Real.log (puncturePos P.baseModulus) ≤ logNorm (x - (puncturePos P.baseModulus : ℂ)) := Real.log_le_log hp0 hm
  have l2 : Real.log (puncturePos P.baseModulus) ≤ logNorm (x + (puncturePos P.baseModulus : ℂ)) := Real.log_le_log hp0 hm'
  rcases le_or_gt 0 (logNorm (twistCoordOfLog P.baseModulus x)) with hv | hv
  · rw [abs_of_nonneg hv] at h10
    have := abs_le.1 (hcmp.2 (by linarith))
    linarith
  · rw [abs_of_neg hv] at h10
    have := abs_le.1 (hcmp.1 (by linarith))
    linarith

theorem eventually_norm_lt_and_abs_logNorm_sub_lt (P : LengthIndependentData) (hS : P.StandardHypotheses) {x : ℂ} (hx1 : ‖x‖ ≤ 3 * Real.exp (-(2 * P.baseModulus)))
    (hc : ContinuousAt (fun y => logNorm (twistCoordOfLog P.baseModulus y)) x) :
    ∀ᶠ y in 𝓝 x, ‖y‖ < 4 * Real.exp (-(2 * P.baseModulus)) ∧ |logNorm (twistCoordOfLog P.baseModulus y) - logNorm (twistCoordOfLog P.baseModulus x)| < 1 := by
  have h1 : ∀ᶠ y in 𝓝 x, |logNorm (twistCoordOfLog P.baseModulus y) - logNorm (twistCoordOfLog P.baseModulus x)| < 1 := by
    filter_upwards [hc.eventually (Metric.ball_mem_nhds (logNorm (twistCoordOfLog P.baseModulus x)) one_pos)] with y hy
    rwa [Real.dist_eq] at hy
  have h2 : ∀ᶠ y in 𝓝 x, ‖y‖ < 4 * Real.exp (-(2 * P.baseModulus)) :=
    (continuous_norm.tendsto x).eventually (gt_mem_nhds (by linarith [Real.exp_pos (-(2 * P.baseModulus))]))
  filter_upwards [h1, h2] with y a b using ⟨b, a⟩

theorem eventually_twistCoordOfLog_twistedCoordinate_eq (P : LengthIndependentData) (hS : P.StandardHypotheses) (hAth : TwoArtanhHalfProperties) {l a : ℝ} (hl : P.baseModulus ≤ l) {x : ℂ}
    (hx1 : ‖x‖ ≤ 3 * Real.exp (-(2 * P.baseModulus))) (hxv : 10 < |logNorm (twistCoordOfLog P.baseModulus x)|)
    (hc : ContinuousAt (fun y => logNorm (twistCoordOfLog P.baseModulus y)) x) :
    ∀ᶠ y in 𝓝 x, twistCoordOfLog l (P.twistedCoordinate l a y) = exp ((a * P.twists.radialTwist (logNorm (twistCoordOfLog P.baseModulus x)) : ℝ) * I) * twistCoordOfLog P.baseModulus y := by
  have hl0 := baseModulus_ge_twenty_two_hundred P hS
  have hsm := four_mul_exp_neg_two_baseModulus_lt P hS
  have hl10 : 10 < l := by linarith
  filter_upwards [eventually_norm_lt_and_abs_logNorm_sub_lt P hS hx1 hc] with y ⟨hy1, hy2⟩
  have hy1' : ‖y‖ < 1 := by linarith
  have hXX : ‖localCoordAtOne (exp y)‖ ≤ Real.exp (-(2 * P.baseModulus) + min P.baseModulus l / 2) := by
    rw [min_eq_left hl, Real.exp_add]
    have h6 : 6 ≤ Real.exp (P.baseModulus / 2) := by linarith [Real.add_one_le_exp (P.baseModulus / 2)]
    have := (hAth.norm_localCoord_exp_bounds y hy1'.le).2
    have hp := Real.exp_pos (-(2 * P.baseModulus))
    nlinarith
  rw [(hS.coordinateFamilySpec.twistCoordOfLog_twistedCoordinate l a hl10 y).1 hy1', hS.modulusChangeSpec.twistCoordOfLog_map_of_deep P.baseModulus l (by linarith) hl10 y hy1' hXX, LengthIndependentData.radialTwistMap,
    radialTwist_eq_of_abs_sub_lt_one P hxv hy2, mul_comm]

theorem abs_det_fderiv_eq_of_eventuallyEq {Z W V U : ℂ → ℂ} {x κ c : ℂ} (hc : ‖c‖ = 1) (hZ : Z =ᶠ[𝓝 x] fun y => W y + κ)
    (hloc : (fun y => V (W y)) =ᶠ[𝓝 x] fun y => c * U y) (hW : DifferentiableAt ℝ W x)
    (hV : DifferentiableAt ℂ V (W x)) (hU : DifferentiableAt ℂ U x) :
    |(fderiv ℝ Z x).det| * Complex.normSq (deriv V (W x)) = Complex.normSq (deriv U x) := by
  have e1 : fderiv ℝ Z x = fderiv ℝ W x := by rw [hZ.fderiv_eq, fderiv_add_const]
  have e2 : fderiv ℝ (fun y => V (W y)) x = (deriv V (W x) • (1 : ℂ →L[ℝ] ℂ)).comp (fderiv ℝ W x) :=
    (hV.hasDerivAt.complexToReal_fderiv.comp x hW.hasFDerivAt).fderiv
  have e3 : fderiv ℝ (fun y => V (W y)) x = ((c * deriv U x) • (1 : ℂ →L[ℝ] ℂ)) := by
    rw [hloc.fderiv_eq]; exact ((hU.hasDerivAt.const_mul c).complexToReal_fderiv).fderiv
  have e4 := congrArg ContinuousLinearMap.det (e2.symm.trans e3)
  have hc2 : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq, hc, one_pow]
  have e5 : (((deriv V (W x) • (1 : ℂ →L[ℝ] ℂ)).comp (fderiv ℝ W x) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) =
      ((deriv V (W x) • (1 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ∘ₗ ((fderiv ℝ W x : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) :=
    rfl
  rw [ContinuousLinearMap.det, e5, LinearMap.det_comp, ← ContinuousLinearMap.det,
    ← ContinuousLinearMap.det, det_smul_one_eq_normSq, det_smul_one_eq_normSq, map_mul, hc2, one_mul] at e4
  rw [e1]
  rcases (Complex.normSq_nonneg (deriv V (W x))).eq_or_lt with h | h
  · rw [← h] at e4 ⊢; simp at e4; rw [mul_zero, ← e4]
  · have hd : 0 ≤ (fderiv ℝ W x).det := by
      by_contra hn
      have := mul_neg_of_pos_of_neg h (not_le.1 hn)
      linarith [Complex.normSq_nonneg (deriv U x)]
    rw [abs_of_nonneg hd, mul_comm, e4]

end MonopoleEquations.CuspAreaDecay
