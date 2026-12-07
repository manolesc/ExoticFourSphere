import MonopoleEquations.CuspNeckDensities.CuspUniformDerivBounds
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

section
variable {P : LengthIndependentData} {K : ℝ} {x₀ : ℂ} [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold]

def chartDensity (P : LengthIndependentData) (x₀ : ℂ) (t : ℝ) (q : ℝ × ℂ) : ℝ :=
  selfInteractionTerm P.constants.lengthOffset t (P.cuspDepthOfData x₀ - 2 * logNormSign P x₀ * cuspScale P x₀ * q.2.re) + 2 * Real.log (cuspScale P x₀)

lemma CentreHypotheses.lengthOffset_add_cuspDepth_pos (h : CentreHypotheses P K x₀) : 0 < P.constants.lengthOffset + P.cuspDepthOfData x₀ := by
  have := h.one_le_lengthOffset; have := h.standardHypotheses.cuspDepthProperties.cuspDepth_nonneg x₀; linarith

lemma CentreHypotheses.le_one_sub_logNormSign_mul_re (h : CentreHypotheses P K x₀) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) : 199 / 200 ≤ 1 - 2 * logNormSign P x₀ * neckRadiusFactor * ξ.re := by
  have hn : |ξ.re| ≤ 1 := (abs_re_le_norm ξ).trans (mem_ball_zero_iff.mp hξ).le
  have : |2 * logNormSign P x₀ * neckRadiusFactor * ξ.re| ≤ 1 / 200 := by
    rw [abs_mul, abs_mul, abs_mul, abs_two, neckRadiusFactor]
    rcases h.logNormSign_eq_one_or_neg_one with e | e <;> rw [e] <;> norm_num <;> linarith
  linarith [le_abs_self (2 * logNormSign P x₀ * neckRadiusFactor * ξ.re)]

lemma CentreHypotheses.lengthOffset_add_sub_eq_mul (h : CentreHypotheses P K x₀) (ξ : ℂ) : P.constants.lengthOffset + (P.cuspDepthOfData x₀ - 2 * logNormSign P x₀ * cuspScale P x₀ * ξ.re) =
    (P.constants.lengthOffset + P.cuspDepthOfData x₀) * (1 - 2 * logNormSign P x₀ * neckRadiusFactor * ξ.re) := by
  rw [cuspScale]; ring

def CentreHypotheses.normalFormParams (h : CentreHypotheses P K x₀) {t : ℝ} (ht : P.InScaleRange t) (hts : t * (P.constants.lengthOffset + P.cuspDepthOfData x₀) ≤ 1 / 2) : CuspParameter :=
  ⟨(logNormSign P x₀, t * (P.constants.lengthOffset + P.cuspDepthOfData x₀), t * P.constants.lengthOffset), h.logNormSign_eq_one_or_neg_one, mul_nonneg ht.1 h.lengthOffset_add_cuspDepth_pos.le, hts,
    mul_nonneg ht.1 (by linarith [h.one_le_lengthOffset]), by
      have := h.standardHypotheses.cuspDepthProperties.cuspDepth_nonneg x₀; nlinarith [ht.1]⟩

lemma CentreHypotheses.chartDensity_eq_normalizedLogDensity (h : CentreHypotheses P K x₀) {t : ℝ} (ht : P.InScaleRange t) (hts : t * (P.constants.lengthOffset + P.cuspDepthOfData x₀) ≤ 1 / 2)
    {q : ℝ × ℂ} (hq : q ∈ realProdUnitBall) : chartDensity P x₀ t q = normalizedLogDensity P.constants.lengthOffset (h.normalFormParams ht hts) q := by
  have hy := h.le_one_sub_logNormSign_mul_re hq.2
  have hs := h.lengthOffset_add_cuspDepth_pos; have hA : 0 < P.constants.lengthOffset := by linarith [h.one_le_lengthOffset]
  have hr : (0 : ℝ) < neckRadiusFactor := neckRadiusFactor_pos
  unfold chartDensity normalizedLogDensity selfInteractionTerm; rw [h.lengthOffset_add_sub_eq_mul]
  simp only [CentreHypotheses.normalFormParams, smul_eq_mul]
  rw [cuspScale, Real.log_div (by positivity) hA.ne', Real.log_mul hs.ne' (by linarith),
    Real.log_mul hr.ne' hs.ne', Real.log_mul hr.ne' hA.ne']
  ring_nf

variable [Fact ProfileFunctionProperties] [Fact TraceSecondDerivRules] [Fact CarriesHolomorphicallySpec]

lemma CentreHypotheses.le_traceSecondDeriv_chartDensity (h : CentreHypotheses P K x₀) {t : ℝ} (ht : P.InScaleRange t) (hts : t * (P.constants.lengthOffset + P.cuspDepthOfData x₀) ≤ 1 / 2)
    {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) :
    (1 / 50000 : ℝ) ≤ Laplacian.laplacian (fun y : ℂ => chartDensity P x₀ t (0, y)) ξ := by
  have L := (Fact.out : TraceSecondDerivRules)
  rw [(Fact.out : CarriesHolomorphicallySpec).traceIteratedFDeriv_eq_traceSecondDeriv]
  set c := 2 * logNormSign P x₀ * cuspScale P x₀
  set G0 : ℝ → ℝ := fun r => P.cuspDepthOfData x₀ - c * r
  set F : ℝ → ℝ := fun l => selfInteractionTerm P.constants.lengthOffset t l + 2 * Real.log (cuspScale P x₀)
  have hsm0 : ∀ z, IsSmoothNear G0 z := fun z => Filter.Eventually.of_forall fun _ =>
    (contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffAt
  have hre : ∀ z : ℂ, IsSmoothNear (fun y : ℂ => y.re) z := fun z => Filter.Eventually.of_forall fun _ =>
    reCLM.contDiff.contDiffAt
  have hu := L.traceSecondDeriv_comp (u := fun y : ℂ => y.re) (F := G0) (z := ξ) (hre ξ) (hsm0 _)
  have hd0 : deriv G0 = fun _ => -c := by
    funext r; simp only [G0]
    rw [deriv_const_sub, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
  have hdd0 : deriv (deriv G0) = fun _ => 0 := by rw [hd0]; funext r; simp
  rw [hdd0, hd0, (L.traceSecondDeriv_re ξ).1, (L.traceSecondDeriv_re ξ).2] at hu
  simp only [mul_zero, zero_mul, add_zero, mul_one] at hu
  set u : ℂ → ℝ := fun y => G0 y.re
  have hy := h.le_one_sub_logNormSign_mul_re hξ
  have hs := h.lengthOffset_add_cuspDepth_pos
  have hA : 0 < P.constants.lengthOffset := by linarith [h.one_le_lengthOffset]
  have hpos : 0 < P.constants.lengthOffset + u ξ := by
    simp only [u, G0, c]; rw [h.lengthOffset_add_sub_eq_mul]; positivity
  have hlt : t * (P.constants.lengthOffset + u ξ) < 1 := by
    simp only [u, G0, c]; rw [h.lengthOffset_add_sub_eq_mul]
    have : 1 - 2 * logNormSign P x₀ * neckRadiusFactor * ξ.re ≤ 201 / 200 := by
      have hn : |ξ.re| ≤ 1 := (abs_re_le_norm ξ).trans (mem_ball_zero_iff.mp hξ).le
      have : |2 * logNormSign P x₀ * neckRadiusFactor * ξ.re| ≤ 1 / 200 := by
        rw [abs_mul, abs_mul, abs_mul, abs_two, neckRadiusFactor]
        rcases h.logNormSign_eq_one_or_neg_one with e | e <;> rw [e] <;> norm_num <;> linarith
      linarith [neg_abs_le (2 * logNormSign P x₀ * neckRadiusFactor * ξ.re)]
    nlinarith [ht.1]
  obtain ⟨hGs, hGc⟩ := (Fact.out : ProfileFunctionProperties).inv_sq_le_deriv_deriv_ownTerm P.constants.lengthOffset t (u ξ) hA ht.1 hpos hlt
  have hFs : IsSmoothNear F (u ξ) := by
    filter_upwards [hGs] with l hl using hl.add contDiffAt_const
  have hc := L.traceSecondDeriv_comp (u := u) (F := F) (z := ξ) (by
      filter_upwards [hre ξ] with y _ using (hsm0 _).self_of_nhds.comp y reCLM.contDiff.contDiffAt) hFs
  have hUe : (fun y : ℂ => chartDensity P x₀ t (0, y)) = fun y => F (u y) := rfl
  rw [hUe, hc.1]
  have hlap : traceSecondDeriv u ξ = 0 := hu.1
  have hgr : gradNormSq u ξ = c ^ 2 := by rw [hu.2]; ring
  have hdF : deriv (deriv F) (u ξ) = deriv (deriv (selfInteractionTerm P.constants.lengthOffset t)) (u ξ) := by
    have : deriv F = deriv (selfInteractionTerm P.constants.lengthOffset t) := by funext l; simp only [F]; exact deriv_add_const _
    rw [this]
  rw [hlap, hgr, hdF, mul_zero, zero_add]
  have hc2 : c ^ 2 = 4 * cuspScale P x₀ ^ 2 := by
    simp only [c]; rcases h.logNormSign_eq_one_or_neg_one with e | e <;> rw [e] <;> ring
  rw [hc2]
  have hAu : P.constants.lengthOffset + u ξ ≤ (P.constants.lengthOffset + P.cuspDepthOfData x₀) * (201 / 200) := by
    simp only [u, G0, c]; rw [h.lengthOffset_add_sub_eq_mul]
    have hn : |ξ.re| ≤ 1 := (abs_re_le_norm ξ).trans (mem_ball_zero_iff.mp hξ).le
    have : |2 * logNormSign P x₀ * neckRadiusFactor * ξ.re| ≤ 1 / 200 := by
      rw [abs_mul, abs_mul, abs_mul, abs_two, neckRadiusFactor]
      rcases h.logNormSign_eq_one_or_neg_one with e | e <;> rw [e] <;> norm_num <;> linarith
    have := neg_abs_le (2 * logNormSign P x₀ * neckRadiusFactor * ξ.re)
    nlinarith
  have hrs : cuspScale P x₀ = (P.constants.lengthOffset + P.cuspDepthOfData x₀) / 400 := by rw [cuspScale, neckRadiusFactor]; ring
  have key : (1 / 50000 : ℝ) ≤ ((P.constants.lengthOffset + u ξ) ^ 2)⁻¹ * (4 * cuspScale P x₀ ^ 2) := by
    rw [hrs, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have h0 : 0 ≤ P.constants.lengthOffset + u ξ := hpos.le
    have : (P.constants.lengthOffset + u ξ) ^ 2 ≤ ((P.constants.lengthOffset + P.cuspDepthOfData x₀) * (201 / 200)) ^ 2 := pow_le_pow_left₀ h0 hAu 2
    nlinarith
  exact key.trans (mul_le_mul_of_nonneg_right hGc (by positivity))

lemma CentreHypotheses.log_cuspDepth_cuspChart_sub_log_eq (h : CentreHypotheses P K x₀) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) :
    Real.log (P.constants.lengthOffset + P.cuspDepthOfData (cuspChart P x₀ ξ)) - Real.log (P.constants.lengthOffset + P.cuspDepthOfData x₀) = Real.log (1 - 2 * logNormSign P x₀ * neckRadiusFactor * ξ.re) := by
  rw [h.cuspDepth_cuspChart hξ, h.lengthOffset_add_sub_eq_mul, Real.log_mul h.lengthOffset_add_cuspDepth_pos.ne' (by linarith [h.le_one_sub_logNormSign_mul_re hξ])]; ring

lemma CentreHypotheses.norm_fderiv_log_cuspDepth_cuspChart_le (h : CentreHypotheses P K x₀) {ξ : ℂ} (hξ : ξ ∈ ball (0 : ℂ) 1) :
    ‖fderiv ℝ (fun ξ => Real.log (P.constants.lengthOffset + P.cuspDepthOfData (cuspChart P x₀ ξ))) ξ‖ ≤ 1 / 100 := by
  set s := P.constants.lengthOffset + P.cuspDepthOfData x₀
  set c' := -(2 * logNormSign P x₀ * cuspScale P x₀)
  have hs := h.lengthOffset_add_cuspDepth_pos
  have e : (fun ξ => Real.log (P.constants.lengthOffset + P.cuspDepthOfData (cuspChart P x₀ ξ))) =ᶠ[𝓝 ξ] fun ξ => Real.log (s + (c' • reCLM) ξ) := by
    filter_upwards [isOpen_ball.mem_nhds hξ] with y hy
    rw [h.cuspDepth_cuspChart hy]; simp only [ContinuousLinearMap.smul_apply, reCLM_apply, smul_eq_mul, s, c']; ring_nf
  have hf : s + (c' • reCLM) ξ = s * (1 - 2 * logNormSign P x₀ * neckRadiusFactor * ξ.re) := by
    simp only [ContinuousLinearMap.smul_apply, reCLM_apply, smul_eq_mul, s, c', cuspScale]; ring
  have hy := h.le_one_sub_logNormSign_mul_re hξ
  have hpos : 0 < s + (c' • reCLM) ξ := by rw [hf]; positivity
  have hd := ((c' • reCLM).hasFDerivAt (x := ξ)).const_add s |>.log hpos.ne'
  rw [e.fderiv_eq, hd.fderiv, norm_smul, norm_smul, Complex.reCLM_norm, mul_one, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_inv, abs_of_pos hpos, hf]
  have hc : |c'| = 2 * cuspScale P x₀ := by
    simp only [c']; rw [abs_neg, abs_mul, abs_mul, abs_two, abs_of_pos h.cuspScale_pos]
    rcases h.logNormSign_eq_one_or_neg_one with e | e <;> rw [e] <;> simp
  rw [hc, cuspScale, neckRadiusFactor, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  have hs' : s = P.constants.lengthOffset + P.cuspDepthOfData x₀ := rfl
  rw [neckRadiusFactor] at hy; rw [hs']; nlinarith

lemma isSmoothNear_and_iteratedFDeriv_le_of_eqOn {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {S : Set E} (hS : IsOpen S) {f g : E → A} {C : ℝ}
    (hg : ∀ q ∈ S, IsSmoothNear g q ∧ ∀ j ≤ 15, ‖iteratedFDeriv ℝ j g q‖ ≤ C) (he : ∀ q ∈ S, f q = g q) :
    ∀ q ∈ S, IsSmoothNear f q ∧ ∀ j ≤ 15, ‖iteratedFDeriv ℝ j f q‖ ≤ C := by
  intro q hq
  have hfg : f =ᶠ[𝓝 q] g := by filter_upwards [hS.mem_nhds hq] with y hy using he y hy
  refine ⟨?_, fun j hj => ?_⟩
  · filter_upwards [(hg q hq).1, hfg.eventuallyEq_nhds] with y hy hy'
    exact hy.congr_of_eventuallyEq hy'
  · rw [(hfg.iteratedFDeriv ℝ j).eq_of_nhds]; exact (hg q hq).2 j hj

end
end MonopoleEquations.CuspCharts
