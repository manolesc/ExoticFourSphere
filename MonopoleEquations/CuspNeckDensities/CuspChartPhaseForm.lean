import MonopoleEquations.CuspNeckDensities.CuspChartHolomorphicCoordinate
open scoped ContDiff Topology Real ComplexConjugate
open Metric Set Filter Complex FourManifoldQuotient
noncomputable section
namespace MonopoleEquations.CuspCharts
open MonopoleEquations.SurfaceDegenerationHypotheses MonopoleEquations.BubbleGluing

def ofRealReCLM : ℂ →L[ℝ] ℂ := ofRealCLM.comp reCLM
def ofRealImCLM : ℂ →L[ℝ] ℂ := ofRealCLM.comp imCLM
@[simp] lemma ofRealReCLM_apply (z : ℂ) : ofRealReCLM z = (z.re : ℂ) := rfl
@[simp] lemma ofRealImCLM_apply (z : ℂ) : ofRealImCLM z = (z.im : ℂ) := rfl

section
variable (P : LengthIndependentData)
def chartLogDeriv (x₀ : ℂ) : ℂ →L[ℝ] ℂ := if logNormSign P x₀ = 1 then (-(cuspScale P x₀ : ℂ) * I) • ofRealImCLM else (-(cuspScale P x₀ : ℂ)) • ofRealReCLM
def angleShear (x₀ : ℂ) (y : ℂ) : ℝ := -(logNormSign P x₀ * cuspScale P x₀) * y.im
def holomorphicAlphaCoeff (x₀ : ℂ) (τ : ℝ) : ℂ := if logNormSign P x₀ = 1 then ((smoothStep τ * cuspScale P x₀ : ℝ) : ℂ) else -(cuspScale P x₀ : ℂ)

variable {P} {K : ℝ} {x₀ : ℂ} [Fact TwoArtanhHalfProperties] [Fact PunctureEstimatesHold]

lemma inv_mul_norm_expScaledCuspCoord (h : CentreHypotheses P K x₀) (y : ℂ) : (expScaledCuspCoord P x₀ y)⁻¹ * (‖expScaledCuspCoord P x₀ y‖ : ℂ) =
    (cuspMapCentre P x₀)⁻¹ * (‖cuspMapCentre P x₀‖ : ℂ) * exp (-(cuspScale P x₀ : ℂ) * I * (y.im : ℂ)) := by
  have e : -((cuspScale P x₀ : ℂ) * y) + ((cuspScale P x₀ * y.re : ℝ) : ℂ) = -(cuspScale P x₀ : ℂ) * I * (y.im : ℂ) := by
    apply Complex.ext <;> simp
  unfold expScaledCuspCoord
  rw [norm_mul, Complex.norm_exp, mul_inv, ← Complex.exp_neg, ofReal_mul, ofReal_exp, ← e, Complex.exp_add]
  simp only [re_ofReal_mul, ofReal_mul]; ring

lemma inv_norm_expScaledCuspCoord (h : CentreHypotheses P K x₀) (y : ℂ) : (((‖expScaledCuspCoord P x₀ y‖)⁻¹ : ℝ) : ℂ) =
    (((‖cuspMapCentre P x₀‖)⁻¹ : ℝ) : ℂ) * exp (-(cuspScale P x₀ : ℂ) * (y.re : ℂ)) := by
  unfold expScaledCuspCoord
  rw [norm_mul, Complex.norm_exp, mul_inv, ← Real.exp_neg, ofReal_mul, ofReal_exp]
  congr 2; simp

lemma CentreHypotheses.exists_fibreFactorHorizontalNeg_cuspChart_eq_mul_exp (h : CentreHypotheses P K x₀) : ∃ Kc : ℂ, Kc ≠ 0 ∧ ∀ y ∈ ball (0 : ℂ) 1,
    P.fibreFactorHorizontalNeg 0 0 (cuspChart P x₀ y) = Kc * exp (chartLogDeriv P x₀ y) := by
  have hv := h.cuspMapCentre_ne_zero
  have hnv : (‖cuspMapCentre P x₀‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
  rcases h.logNormSign_eq_one_or_neg_one with he | he
  · refine ⟨-((cuspMapCentre P x₀)⁻¹ * (‖cuspMapCentre P x₀‖ : ℂ)) * exp (((π / 2 / 2 : ℝ) : ℂ) * I), ?_, fun y hy => ?_⟩
    · exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hv) hnv)) (Complex.exp_ne_zero _)
    have k := h.le_neg_logNormSign_mul_logNorm hy; rw [he] at k; have := h.thirty_le; have := h.twenty_le_initialDepth
    have hV := h.expScaledCuspCoord_ne_zero y
    have hs := h.norm_expScaledCuspCoord_le_of_sign_eq_one he hy
    simp only [LengthIndependentData.fibreFactorHorizontalNeg, latticePoint_zero_zero, sub_zero, h.twistCoordOfLog_cuspChart hy]
    rw [rampedDepthCorrection_horizontalNeg, smoothRamp_of_le (by linarith), h.radialTwist_logNorm_expScaledCuspCoord hy, he]
    have hw : 100 ≤ ‖(conj (expScaledCuspCoord P x₀ y))⁻¹‖ := by
      rw [norm_inv, Complex.norm_conj]
      rw [le_inv_comm₀ (by norm_num) (norm_pos_iff.mpr hV)]; linarith
    rw [cutoffOneSub_of_hundred_le_norm hw]
    have hu : conj (unitVector (-(conj (expScaledCuspCoord P x₀ y))⁻¹)) = -((expScaledCuspCoord P x₀ y)⁻¹ * (‖expScaledCuspCoord P x₀ y‖ : ℂ)) := by
      unfold unitVector; rw [norm_neg, norm_inv, Complex.norm_conj]
      simp [map_neg, map_inv₀, Complex.conj_ofReal]
    rw [hu, inv_mul_norm_expScaledCuspCoord h y, chartLogDeriv, if_pos he]
    simp only [ContinuousLinearMap.smul_apply, ofRealImCLM_apply, smul_eq_mul]
    simp only [neg_zero, zero_div, Real.exp_zero, ofReal_one, one_mul]
    push_cast; ring_nf
  · refine ⟨(((‖cuspMapCentre P x₀‖)⁻¹ : ℝ) : ℂ) * exp (((-(π / 2) / 2 : ℝ) : ℂ) * I), ?_, fun y hy => ?_⟩
    · exact mul_ne_zero (by exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr hv)) (Complex.exp_ne_zero _)
    have k := h.le_neg_logNormSign_mul_logNorm hy; rw [he] at k; have := h.thirty_le; have := h.twenty_le_initialDepth; have := h.initialDepth_add_ten_le
    have hV := h.expScaledCuspCoord_ne_zero y
    have hb := h.le_norm_expScaledCuspCoord_of_sign_eq_neg_one he hy
    simp only [LengthIndependentData.fibreFactorHorizontalNeg, latticePoint_zero_zero, sub_zero, h.twistCoordOfLog_cuspChart hy]
    rw [rampedDepthCorrection_horizontalNeg, smoothRamp_of_add_one_le (by linarith), h.radialTwist_logNorm_expScaledCuspCoord hy, he]
    have hw : ‖(conj (expScaledCuspCoord P x₀ y))⁻¹‖ ≤ 1 / 200 := by
      rw [norm_inv, Complex.norm_conj, inv_le_comm₀ (norm_pos_iff.mpr hV) (by norm_num)]; linarith
    rw [cutoffOneSub_of_norm_le (inv_ne_zero ((map_ne_zero _).mpr hV)) hw]
    have hg : Real.exp (-(2 * logNorm (expScaledCuspCoord P x₀ y)) / 2) = (‖expScaledCuspCoord P x₀ y‖)⁻¹ := by
      rw [show -(2 * logNorm (expScaledCuspCoord P x₀ y)) / 2 = -logNorm (expScaledCuspCoord P x₀ y) by ring, Real.exp_neg, logNorm,
        Real.exp_log (norm_pos_iff.mpr hV)]
    rw [hg, inv_norm_expScaledCuspCoord h y, chartLogDeriv, if_neg (by rw [he]; norm_num)]
    simp only [ContinuousLinearMap.smul_apply, ofRealReCLM_apply, smul_eq_mul, unitVector]
    simp; ring

lemma CentreHypotheses.phaseForm_comp_fderiv_cuspChart (h : CentreHypotheses P K x₀) (τ : ℝ) {y : ℂ} (hy : y ∈ ball (0 : ℂ) 1) :
    (P.phaseForm τ (cuspChart P x₀ y)).comp (fderiv ℝ (cuspChart P x₀) y) =
      fderiv ℝ (fun y => (0 : ℂ) + ((angleShear P x₀ y : ℝ) : ℂ) * I) y +
        fderiv ℝ ((fun z => holomorphicAlphaCoeff P x₀ τ * z) ∘ fun y => y) y := by
  obtain ⟨Kc, hKc, hE⟩ := h.exists_fibreFactorHorizontalNeg_cuspChart_eq_mul_exp
  have hl := h.baseModulus_le_rampedModulus τ
  have hx := h.cuspChart_mem_offPunctures hy
  obtain ⟨hsm, hne, hαA⟩ := h.standardHypotheses.phaseFormProperties.latticePhaseForm_eq_logDerivative_horizontalNeg (P.rampedModulus τ) 0 0 (by linarith [h.ten_lt_baseModulus]) _ hx
    (by rw [latticePoint_zero_zero, sub_zero]; exact h.norm_cuspChart_lt hy)
  have hψ : DifferentiableAt ℝ (cuspChart P x₀) y := ((h.analyticAt_cuspChart hy).differentiableAt).restrictScalars ℝ
  have hEd : DifferentiableAt ℝ (P.fibreFactorHorizontalNeg 0 0) (cuspChart P x₀ y) := hsm.self_of_nhds.differentiableAt (by simp)
  have hEq : P.fibreFactorHorizontalNeg 0 0 ∘ cuspChart P x₀ =ᶠ[𝓝 y] fun y => Kc * exp (chartLogDeriv P x₀ y) := by
    filter_upwards [isOpen_ball.mem_nhds hy] with y' hy' using hE y' hy'
  have hF1 : HasFDerivAt (fun y => Kc * exp (chartLogDeriv P x₀ y)) (Kc • (exp (chartLogDeriv P x₀ y) • chartLogDeriv P x₀)) y :=
    ((chartLogDeriv P x₀).hasFDerivAt.cexp).const_mul Kc
  have t1 : (LengthIndependentData.logDerivative (P.fibreFactorHorizontalNeg 0 0) (cuspChart P x₀ y)).comp (fderiv ℝ (cuspChart P x₀) y) = chartLogDeriv P x₀ := by
    rw [LengthIndependentData.logDerivative, ContinuousLinearMap.smul_comp, ← fderiv_comp y hEd hψ, hEq.fderiv_eq, hF1.fderiv,
      hE y hy, smul_smul, smul_smul, mul_assoc _ Kc, inv_mul_cancel₀ (mul_ne_zero hKc (Complex.exp_ne_zero _)),
      one_smul]
  have hSo : IsOpen (offPunctures P.baseModulus) := ((Fact.out : PunctureEstimatesHold) _ h.ten_lt_baseModulus).isOpen_offPunctures_and_invariant.1
  have hbe : DifferentiableAt ℝ P.cuspDepthOfData (cuspChart P x₀ y) :=
    (h.standardHypotheses.cuspDepthProperties.contDiffOn_cuspDepth.contDiffAt (hSo.mem_nhds hx)).differentiableAt (by simp)
  have hf2 : DifferentiableAt ℝ (fun x => ((-(P.cuspDepthOfData x) / 2 : ℝ) : ℂ)) (cuspChart P x₀ y) := by
    have hf2' : DifferentiableAt ℝ (fun x => -(P.cuspDepthOfData x) / (2:ℝ)) (cuspChart P x₀ y) := by
      simpa [div_eq_mul_inv] using hbe.neg.mul_const (2⁻¹ : ℝ)
    exact ofRealCLM.differentiableAt.comp (cuspChart P x₀ y) hf2'
  have hEq2 : (fun x => ((-(P.cuspDepthOfData x) / 2 : ℝ) : ℂ)) ∘ cuspChart P x₀ =ᶠ[𝓝 y]
      fun y => ((-(P.cuspDepthOfData x₀) / 2 : ℝ) : ℂ) + (((logNormSign P x₀ * cuspScale P x₀ : ℝ) : ℂ) • ofRealReCLM) y := by
    filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
    simp only [Function.comp, h.cuspDepth_cuspChart hy', ContinuousLinearMap.smul_apply, ofRealReCLM_apply, smul_eq_mul]; push_cast; ring
  have hF2 : HasFDerivAt (fun y => ((-(P.cuspDepthOfData x₀) / 2 : ℝ) : ℂ) + (((logNormSign P x₀ * cuspScale P x₀ : ℝ) : ℂ) • ofRealReCLM) y)
      (((logNormSign P x₀ * cuspScale P x₀ : ℝ) : ℂ) • ofRealReCLM) y :=
    ((((logNormSign P x₀ * cuspScale P x₀ : ℝ) : ℂ) • ofRealReCLM).hasFDerivAt).const_add _
  have t2 : (fderiv ℝ (fun x => ((-(P.cuspDepthOfData x) / 2 : ℝ) : ℂ)) (cuspChart P x₀ y)).comp (fderiv ℝ (cuspChart P x₀) y) =
      ((logNormSign P x₀ * cuspScale P x₀ : ℝ) : ℂ) • ofRealReCLM := by
    rw [← fderiv_comp y hf2 hψ, hEq2.fderiv_eq, hF2.fderiv]
  have r1 : (fun y => (0 : ℂ) + ((angleShear P x₀ y : ℝ) : ℂ) * I) = ⇑((-((logNormSign P x₀ * cuspScale P x₀ : ℝ) : ℂ) * I) • ofRealImCLM) := by
    funext y; simp [angleShear]; ring
  have r2 : ((fun z => holomorphicAlphaCoeff P x₀ τ * z) ∘ fun y => y) = ⇑(holomorphicAlphaCoeff P x₀ τ • ContinuousLinearMap.id ℝ ℂ) := by
    funext y; simp
  rw [r1, r2, ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  simp only [LengthIndependentData.phaseForm, hαA, Int.cast_zero, zero_smul, sub_zero, ContinuousLinearMap.add_comp,
    ContinuousLinearMap.smul_comp, t1, t2]
  ext1 z
  rcases h.logNormSign_eq_one_or_neg_one with he | he <;>
  · simp only [chartLogDeriv, holomorphicAlphaCoeff, he, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ofRealReCLM_apply,
      ofRealImCLM_apply, smul_eq_mul, ContinuousLinearMap.id_apply]
    norm_num
    apply Complex.ext <;> simp <;> ring

end
end MonopoleEquations.CuspCharts
