import MonopoleEquations.CuspNeckDensities.FaceBaseDensityPositivity
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.InitialDensityTraceSecondDeriv
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

variable [hP : Fact ProfileFunctionProperties] [hL : Fact TraceSecondDerivRules]

lemma traceSecondDeriv_congr {u v : ℂ → ℝ} {z : ℂ} (h : u =ᶠ[𝓝 z] v) : traceSecondDeriv u z = traceSecondDeriv v z := (hL.out.traceSecondDeriv_congr_of_eventuallyEq h).1

lemma harmonic_gradNormSq_pos_const_mul {v : ℂ → ℝ} {W : ℂ} (hv : IsSmoothNear v W) (h0 : traceSecondDeriv v W = 0) (hg : 0 < gradNormSq v W) {a : ℝ}
    (ha : a ≠ 0) : IsSmoothNear (fun y => a * v y) W ∧ traceSecondDeriv (fun y => a * v y) W = 0 ∧ 0 < gradNormSq (fun y => a * v y) W := by
  refine ⟨isSmoothNear_mul (isSmoothNear_const a W) hv, by rw [hL.out.traceSecondDeriv_const_mul a hv, h0, mul_zero], ?_⟩
  have := (hL.out.traceSecondDeriv_comp (F := fun x => a * x) hv (isSmoothNear_of_contDiff (contDiff_const.mul contDiff_id) _)).2
  rw [this]
  have hd : deriv (fun x : ℝ => a * x) (v W) = a := by simp
  rw [hd]; exact mul_pos (by positivity) hg

lemma harmonic_gradNormSq_pos_logNorm_comp {h : ℂ → ℂ} {W : ℂ} (han : AnalyticAt ℂ h W) (h0 : h W ≠ 0) (hd : deriv h W ≠ 0) :
    IsSmoothNear (fun y => logNorm (h y)) W ∧ traceSecondDeriv (fun y => logNorm (h y)) W = 0 ∧ 0 < gradNormSq (fun y => logNorm (h y)) W := by
  obtain ⟨a, b, c⟩ := hL.out.traceSecondDeriv_log_norm han h0
  refine ⟨a, b, ?_⟩
  show 0 < gradNormSq (fun y => Real.log ‖h y‖) W
  rw [c]; exact pow_pos (norm_pos_iff.2 (div_ne_zero hd h0)) 2

lemma harmonic_gradNormSq_pos_const_mul_logNorm_comp {h : ℂ → ℂ} {W : ℂ} (han : AnalyticAt ℂ h W) (h0 : h W ≠ 0) (hd : deriv h W ≠ 0) {a : ℝ}
    (ha : a ≠ 0) : IsSmoothNear (fun y => a * logNorm (h y)) W ∧ traceSecondDeriv (fun y => a * logNorm (h y)) W = 0 ∧
      0 < gradNormSq (fun y => a * logNorm (h y)) W :=
  harmonic_gradNormSq_pos_const_mul (harmonic_gradNormSq_pos_logNorm_comp han h0 hd).1 (harmonic_gradNormSq_pos_logNorm_comp han h0 hd).2.1 (harmonic_gradNormSq_pos_logNorm_comp han h0 hd).2.2 ha

lemma isSmoothNear_and_traceSecondDeriv_logNorm_eq_zero {h : ℂ → ℂ} {W : ℂ} (han : AnalyticAt ℂ h W) (h0 : h W ≠ 0) :
    IsSmoothNear (fun y => 2 * logNorm (h y)) W ∧ traceSecondDeriv (fun y => 2 * logNorm (h y)) W = 0 := by
  obtain ⟨a, b, -⟩ := hL.out.traceSecondDeriv_log_norm han h0
  exact ⟨isSmoothNear_mul (isSmoothNear_const 2 W) a, by
    show traceSecondDeriv (fun y => 2 * Real.log ‖h y‖) W = 0
    rw [hL.out.traceSecondDeriv_const_mul 2 a, b, mul_zero]⟩

lemma two_re_harmonic_and_gradNormSq_pos (W : ℂ) : IsSmoothNear (fun y : ℂ => 2 * y.re) W ∧ traceSecondDeriv (fun y : ℂ => 2 * y.re) W = 0 ∧
    0 < gradNormSq (fun y : ℂ => 2 * y.re) W := by
  have hs : IsSmoothNear (fun y : ℂ => y.re) W := isSmoothNear_of_contDiff reCLM.contDiff W
  exact harmonic_gradNormSq_pos_const_mul hs (hL.out.traceSecondDeriv_re W).1 (by rw [(hL.out.traceSecondDeriv_re W).2]; norm_num) two_ne_zero

lemma traceSecondDeriv_selfInteractionTerm_comp_pos {u : ℂ → ℝ} {W : ℂ} (hu : IsSmoothNear u W) (h0 : traceSecondDeriv u W = 0) (hg : 0 < gradNormSq u W) {A s : ℝ}
    (hA : 0 < A) (hs : 0 ≤ s) (hx : 0 < A + u W) (hx' : s * (A + u W) < 1) :
    IsSmoothNear (fun y => selfInteractionTerm A s (u y)) W ∧ 0 < traceSecondDeriv (fun y => selfInteractionTerm A s (u y)) W ∧
    IsSmoothNear (fun y => selfInteractionTerm A s (u y) + farInteractionTerm A s (u y)) W ∧ 0 < traceSecondDeriv (fun y => selfInteractionTerm A s (u y) + farInteractionTerm A s (u y)) W := by
  obtain ⟨gs, gc⟩ := hP.out.inv_sq_le_deriv_deriv_ownTerm A s (u W) hA hs hx hx'
  obtain ⟨fs, fc⟩ := hP.out.deriv_deriv_farTerm_nonneg A s (u W) hs hx.le hx'
  have hG := (hL.out.traceSecondDeriv_comp hu gs).1
  have hF := (hL.out.traceSecondDeriv_comp hu fs).1
  have gpos : 0 < traceSecondDeriv (fun y => selfInteractionTerm A s (u y)) W := by
    rw [hG, h0, mul_zero, zero_add]
    exact mul_pos (lt_of_lt_of_le (by positivity) gc) hg
  have sG : IsSmoothNear (fun y => selfInteractionTerm A s (u y)) W := isSmoothNear_comp gs hu
  have sF : IsSmoothNear (fun y => farInteractionTerm A s (u y)) W := isSmoothNear_comp fs hu
  refine ⟨sG, gpos, isSmoothNear_add sG sF, ?_⟩
  rw [(hL.out.traceSecondDeriv_add_sub sG sF).1, hF, h0, mul_zero, zero_add]
  exact add_pos_of_pos_of_nonneg gpos (mul_nonneg fc hg.le)

lemma scaleOfModulus_pos (c : ConstantChoice) {l : ℝ} (hl : 0 < l) (hA : 0 < c.lengthOffset) : 0 < scaleOfModulus c l := by
  unfold scaleOfModulus; positivity
lemma scaleOfModulus_mul_lt_one (c : ConstantChoice) {l x : ℝ} (hl : 0 < l) (hA : 0 < c.lengthOffset) (hx : x < 2 * l + c.lengthOffset) :
    scaleOfModulus c l * (c.lengthOffset + x) < 1 := by
  unfold scaleOfModulus; rw [inv_mul_lt_iff₀ (by positivity)]; linarith

section
variable (P : LengthIndependentData) (hU : P.InitialDensityProperties)
include hU

lemma traceSecondDeriv_initialDensity_pos_of_re_mem_neck {l t : ℝ} (hl : P.baseModulus / 2 < l) (hl0 : 0 < l) (hA : 0 < P.constants.lengthOffset) {W : ℂ}
    (h1 : P.constants.terminalDepth + 1 < 2 * W.re) (h2 : 2 * W.re < 2 * l - (P.constants.terminalDepth + 1)) (hs3 : 0 ≤ P.constants.terminalDepth) :
    0 < traceSecondDeriv (initialDensity P.constants l t) W := by
  have ho : IsOpen {y : ℂ | P.constants.terminalDepth + 1 < 2 * y.re ∧ 2 * y.re < 2 * l - (P.constants.terminalDepth + 1)} :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun y : ℂ => 2 * y.re)).inter
      (isOpen_lt (by fun_prop : Continuous fun y : ℂ => 2 * y.re) continuous_const)
  have he : initialDensity P.constants l t =ᶠ[𝓝 W] fun y => selfInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants l) (2 * y.re) + farInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants l) (2 * y.re) := by
    filter_upwards [ho.mem_nhds ⟨h1, h2⟩] with y hy
    exact hU.initialDensity_eq_neckProfile_of_re l t hl y hy.1.le hy.2.le
  rw [traceSecondDeriv_congr he]
  obtain ⟨a, b, c⟩ := two_re_harmonic_and_gradNormSq_pos W
  exact (traceSecondDeriv_selfInteractionTerm_comp_pos a b c hA (scaleOfModulus_pos P.constants hl0 hA).le (by linarith) (scaleOfModulus_mul_lt_one P.constants hl0 hA (by linarith))).2.2.2

lemma traceSecondDeriv_initialDensity_pos_of_coord_mem_neck (hAth : TwoArtanhHalfProperties) {l t : ℝ} (hl : P.baseModulus / 2 < l) (hl0 : 0 < l) (hA : 0 < P.constants.lengthOffset) {W : ℂ}
    (hW : ‖W‖ < 1) (hW0 : W ≠ 0) (h1 : P.constants.terminalDepth + 1 < -logNorm (localCoordAtOne (exp W)))
    (h2 : -logNorm (localCoordAtOne (exp W)) < 2 * l - (P.constants.terminalDepth + 1)) (hs3 : 0 ≤ P.constants.terminalDepth) : 0 < traceSecondDeriv (initialDensity P.constants l t) W := by
  set h : ℂ → ℂ := fun y => localCoordAtOne (exp y) with hh
  obtain ⟨-, han, hd⟩ := hAth.twoArtanhHalf_localCoord_exp W (by linarith)
  have hne : h W ≠ 0 := by
    have := (hAth.norm_localCoord_exp_bounds W hW.le).1
    intro h0; rw [hh] at h0; simp only [h0, norm_zero] at this
    exact hW0 (norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _)))
  have hc : ContinuousAt (fun y => -logNorm (h y)) W := (contDiffAt_of_isSmoothNear (isSmoothNear_neg (isSmoothNear_logNorm_comp (isSmoothNear_of_analyticAt han) hne))).continuousAt
  have he : initialDensity P.constants l t =ᶠ[𝓝 W] fun y => (selfInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants l) (-logNorm (h y)) + farInteractionTerm P.constants.lengthOffset (scaleOfModulus P.constants l) (-logNorm (h y))) +
      2 * logNorm (deriv h y / h y) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hW), eventually_ne_nhds hW0,
      hc.eventually (lt_mem_nhds h1), hc.eventually (gt_mem_nhds h2)] with y hy hy0 hy1 hy2
    exact hU.initialDensity_eq_neckProfile_of_near_zero l t hl y (mem_ball_zero_iff.1 hy) hy0 hy1.le hy2.le
  rw [traceSecondDeriv_congr he]
  have hk : AnalyticAt ℂ (fun y => deriv h y / h y) W := han.deriv.div han hne
  obtain ⟨s2, l2⟩ := isSmoothNear_and_traceSecondDeriv_logNorm_eq_zero hk (div_ne_zero hd hne)
  obtain ⟨a, b, c⟩ := harmonic_gradNormSq_pos_const_mul_logNorm_comp han hne hd (a := -1) (by norm_num)
  have e : (fun y => (-1 : ℝ) * logNorm (h y)) = fun y => -logNorm (h y) := by funext y; ring
  rw [e] at a b c
  obtain ⟨-, -, s1, p1⟩ := traceSecondDeriv_selfInteractionTerm_comp_pos a b c hA (scaleOfModulus_pos P.constants hl0 hA).le (by linarith) (scaleOfModulus_mul_lt_one P.constants hl0 hA (by linarith))
  rw [(hL.out.traceSecondDeriv_add_sub s1 s2).1, l2, add_zero]; exact p1
end

end MonopoleEquations.InitialDensityTraceSecondDeriv
